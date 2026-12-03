"""Mechanical checks for the revised manuscript and the compiled evidence ledger."""

from collections import Counter
import hashlib
from pathlib import Path
import re


MANUSCRIPT = 'paper-revised/bcck-formalization-revision.tex'
BIBLIOGRAPHY = 'paper-revised/bibfilerev.bib'
STANDARD_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
EVIDENCE_FIELDS = ('partial_lean_evidence', 'candidate_lean_binding',
                   'superseded_in_revised_source', 'revised_review')
REVISED_STATUSES = {'lean', 'documentary', 'superseded', 'excluded', 'pending'}
SIMULATION_IDS = {'BCCK-P194-01'} | {f'BCCK-P195-{i:02d}' for i in range(1, 6)} | {
    f'BCCK-P196-{i:02d}' for i in range(1, 11)}
SUPERSEDED_IDS = {'BCCK-P092-02'} | {f'BCCK-P151-{i:02d}' for i in range(10, 17)}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def span_hash(lines, start, end):
    return hashlib.sha256('\n'.join(lines[start - 1:end]).encode()).hexdigest()


def tex_labels(lines):
    for number, line in enumerate(lines, start=1):
        active = re.split(r'(?<!\\)%', line, maxsplit=1)[0]
        for label in re.findall(r'\\label\{([^{}]+)\}', active):
            yield label, number


def revised_status(atom):
    if 'revised_review' in atom:
        return atom['revised_review']['status']
    if any(not occurrence['revised_source']['text_unchanged']
           for occurrence in atom['source_occurrences']):
        return 'pending'
    return {'verified-narrow-source-atom': 'lean',
            'verified-documentary-source-atom': 'documentary',
            'pending': 'pending'}[atom['verification_status']]


def verify_revised(root, inventory, atoms, original_lines, original_paragraphs, require):
    revision = inventory['revised_reindex']
    digest = sha256(root / MANUSCRIPT)
    require('revised-manuscript-hash',
            revision['file'] == MANUSCRIPT and revision['revised_sha256'] == digest,
            'the ledger is pinned to the current revised TeX')
    require('revised-bibliography-hash',
            revision['bibliography_sha256'] == sha256(root / BIBLIOGRAPHY),
            'the ledger is pinned to the current revised bibliography')
    lines = (root / MANUSCRIPT).read_text().splitlines()
    states = {}
    ranges = {}
    revised_paragraphs = {}
    for atom_id, atom in atoms.items():
        states[atom_id] = revised_status(atom)
        require('revised-status-' + atom_id, states[atom_id] in REVISED_STATUSES,
                'recognized revised assertion status')
        require('revised-exclusion-' + atom_id,
                (states[atom_id] == 'excluded') == (atom_id in SIMULATION_IDS),
                'the explicit scope exclusion covers only the simulation and figure assertions')
        require('revised-supersession-' + atom_id,
                (states[atom_id] == 'superseded') == (atom_id in SUPERSEDED_IDS),
                'only the dropped statements of the revised OU and composition arguments are superseded')
        require('revised-occurrences-' + atom_id, bool(atom['source_occurrences']),
                'every assertion has a source occurrence')
        ranges[atom_id] = []
        for index, occurrence in enumerate(atom['source_occurrences']):
            span = occurrence['revised_source']
            key = f'{atom_id}-{index + 1}'
            lo, hi = span['start_line'], span['end_line']
            require('revised-location-' + key,
                    span['file'] == MANUSCRIPT and span['sha256'] == digest
                    and type(lo) is int and type(hi) is int and 1 <= lo <= hi <= len(lines),
                    'valid locator in the pinned revised TeX')
            require('revised-span-' + key, span['span_sha256'] == span_hash(lines, lo, hi),
                    'revised locator selects the recorded source text')
            ranges[atom_id].append((lo, hi))
            if occurrence.get('source_file') == MANUSCRIPT:
                revised_paragraphs.setdefault(occurrence['paragraph'], set()).add(atom_id)
                unchanged = False
            else:
                start, end = original_paragraphs[occurrence['paragraph']]
                require('archived-occurrence-' + key,
                        (occurrence['start_line'], occurrence['end_line']) == (start, end),
                        'historical occurrence retains its original paragraph locator')
                unchanged = ([line.split() for line in original_lines[start - 1:end]] ==
                             [line.split() for line in lines[lo - 1:hi]])
            require('revised-correspondence-' + key, span['text_unchanged'] is unchanged,
                    'inheritance of previous review requires matching original and revised text')
        review = atom.get('revised_review')
        if review:
            require('revised-review-' + atom_id,
                    review['manuscript_sha256'] == digest and bool(review['correspondence'].strip()),
                    'review disposition applies to the pinned source and states its grounds')
            if review['status'] == 'lean':
                require('revised-proof-' + atom_id,
                        bool(review['declarations']) and bool(review['proof_sources']),
                        'reviewed Lean coverage records declarations and proof-source hashes')
            related = review.get('related_atoms', [])
            require('revised-review-joins-' + atom_id, all(t in atoms for t in related)
                    and (review['status'] != 'superseded' or bool(related)),
                    'references use stable assertion IDs and superseded claims have successors')

    joins = inventory['revised_paragraph_to_atoms']
    require('revised-paragraph-joins',
            {paragraph: set(atom_ids) for paragraph, atom_ids in joins.items()} == revised_paragraphs
            and all(len(atom_ids) == len(set(atom_ids)) for atom_ids in joins.values()),
            'revised-only paragraphs join exactly to their assertion occurrences')
    label_pairs = list(tex_labels(lines))
    labels = dict(label_pairs)
    require('unique-revised-labels', len(labels) == len(label_pairs),
            'each active TeX label occurs once')
    require('exact-revised-label-set', set(revision['labels']) == set(labels),
            'every active TeX label has an indexed occurrence')
    for label, line in labels.items():
        entry = revision['labels'][label]
        linked = entry['atom_ids']
        require('revised-label-' + label, entry['line'] == line and bool(linked)
                and len(set(linked)) == len(linked)
                and all(a in atoms and states[a] != 'superseded'
                        and any(lo <= line <= hi for lo, hi in ranges[a]) for a in linked),
                'label joins to current assertion spans at its exact line')
    return states


def verify_evidence_sources(root, atom, require):
    atom_id = atom['id']
    for field in EVIDENCE_FIELDS:
        for name in atom.get(field, {}).get('declarations', []):
            require(f'declaration-name-{atom_id}-{field}-{name}',
                    isinstance(name, str) and name.startswith(('BCCK.', '_private.BCCK.'))
                    and len(name.split()) == 1,
                    'evidence names a BCCK declaration for the full audit')
    partial = atom.get('partial_lean_evidence', {})
    files = partial.get('source_files') or ([partial['source_file']] if 'source_file' in partial else [])
    hashes = partial.get('source_sha256', [])
    if isinstance(hashes, str):
        hashes = [hashes]
    require('partial-source-count-' + atom_id, len(files) == len(hashes),
            'source names and hashes are paired')
    review = atom.get('revised_review', {})
    for name, digest in list(zip(files, hashes)) + list(review.get('proof_sources', {}).items()):
        path = Path(name)
        require(f'evidence-source-{atom_id}-{name}', not path.is_absolute()
                and '..' not in path.parts and path.parts[:2] == ('lean-bcck', 'BCCK')
                and path.suffix == '.lean' and sha256(root / path) == digest,
                'recorded Lean source bytes match the evidence')


def verify_audit(output, atoms, require):
    counts = re.findall(r'^BCCK_DECLARATION_COUNT (\d+)$', output, flags=re.MULTILINE)
    require('nonempty-actual-audit', len(counts) == 1 and int(counts[0]) > 0,
            'the compiler emitted a nonempty declaration audit')
    records = re.findall(r'^BCCK_DECLARATION (\S+) OWNER (\S+) AXIOMS \[(.*)\]$',
                         output, flags=re.MULTILINE)
    owners = {name: owner for name, owner, _ in records}
    require('audit-record-count', len(owners) == len(records) == int(counts[0]),
            'every environment-audited declaration has a unique recorded axiom closure')
    extras = {axiom for _, _, axioms in records for axiom in axioms.split(', ') if axiom}
    require('audit-axioms', extras <= STANDARD_AXIOMS,
            'audit reports only the three permitted axioms')
    for atom_id, atom in atoms.items():
        declarations = set(atom['lean_declarations'])
        for field in EVIDENCE_FIELDS:
            declarations.update(atom.get(field, {}).get('declarations', []))
        for name in sorted(declarations):
            require(f'audited-binding-{atom_id}-{name}', name in owners,
                    'ledger declaration occurs in the current compiled recursive axiom audit')
        binding = atom.get('lean_binding')
        if binding:
            module = '.'.join(Path(binding['source_file']).with_suffix('').parts[1:])
            require('original-proof-owner-' + atom_id, owners[binding['declaration']] == module,
                    'the previously reviewed declaration retains its recorded source module')
        review = atom.get('revised_review', {})
        if review.get('status') == 'lean':
            proof_modules = {'.'.join(Path(path).with_suffix('').parts[1:])
                             for path in review['proof_sources']}
            require('revised-proof-owners-' + atom_id,
                    {owners[name] for name in review['declarations']} <= proof_modules,
                    'every reviewed declaration is owned by a recorded Lean source')
    return records


def summarize_statuses(states):
    return {'counts': dict(sorted(Counter(states.values()).items())),
            'pending_ids': sorted(atom_id for atom_id, status in states.items() if status == 'pending')}
