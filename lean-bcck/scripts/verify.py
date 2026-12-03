#!/usr/bin/env python3
"""Verify the BCCK package without changing pins or preserved source inputs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from datetime import datetime, timezone

from revised_verification import (BIBLIOGRAPHY, MANUSCRIPT, sha256, summarize_statuses, verify_audit,
                                  verify_evidence_sources, verify_revised)

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--preflight', action='store_true',
                    help='check source, pins and inventory without launching Lean')
parser.add_argument('--require-complete', action='store_true',
                    help='fail if any in-scope revised assertion still awaits review')
parser.add_argument('--output-dir', type=Path, help='save evidence to a separate directory')
options = parser.parse_args()
PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parent
OUT = (options.output_dir or ROOT / 'build/lean-bcck/verification').resolve()
OUT.mkdir(parents=True, exist_ok=True)
report = {'mode': 'preflight' if options.preflight else 'build-and-axioms',
          'started_utc': datetime.now(timezone.utc).isoformat(), 'checks': {},
          'scope': 'Project checks only; mathematical coverage requires independent ledger review.'}


def run(name, command, cwd, env=None):
    with (OUT / f'{name}.log').open('w') as log:
        result = subprocess.run(command, cwd=cwd, env=env, stdout=log, stderr=subprocess.STDOUT)
    report['checks'][name] = {'passed': result.returncode == 0,
                             'log': str(OUT / f'{name}.log')}
    print(f'{name}: {"PASS" if result.returncode == 0 else "FAIL"}', flush=True)
    if result.returncode:
        raise RuntimeError(f'{name} failed; inspect {OUT / f"{name}.log"}')


def uncomment_lean(text):
    """Remove nested Lean comments while preserving lines and quoted strings."""
    result, depth, quoted, i = [], 0, False, 0
    while i < len(text):
        pair = text[i:i + 2]
        if depth:
            if pair == '/-':
                depth += 1
                i += 2
            elif pair == '-/':
                depth -= 1
                i += 2
            else:
                result.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif quoted:
            result.append(text[i])
            if text[i] == '\\' and i + 1 < len(text):
                i += 1
                result.append(text[i])
            elif text[i] == '"':
                quoted = False
            i += 1
        elif pair == '/-':
            depth = 1
            i += 2
        elif pair == '--':
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            quoted = text[i] == '"'
            result.append(text[i])
            i += 1
    if depth:
        raise ValueError('Unterminated Lean block comment')
    return ''.join(result)


def require(name, ok, detail):
    report['checks'][name] = {'passed': bool(ok), 'detail': detail}
    if not ok:
        raise RuntimeError(f'{name}: {detail}')


try:
    pam_manifest = json.loads((ROOT / 'PAM-DEPENDENCIES.json').read_text())
    for module, expected in pam_manifest['source_sha256'].items():
        source_path = ROOT.joinpath('lean', *module.split('.')).with_suffix('.lean')
        actual = hashlib.sha256(source_path.read_bytes()).hexdigest()
        require('pam-source-' + module, actual == expected,
                'exact original Moment-growth dependency source')
    base = json.loads((PACKAGE / 'dependency-baseline.json').read_text())
    digest = sha256
    for name, expected in base['existing_pin_sha256'].items():
        require('pin-' + name, digest(ROOT / 'lean' / name) == expected, name)
    require('bcck-toolchain', (PACKAGE / 'lean-toolchain').read_bytes() ==
            (ROOT / 'lean/lean-toolchain').read_bytes(), 'same Lean pin as PAM')
    require('paper-source', digest(ROOT / base['paper_source']) ==
            base['paper_source_sha256'], 'archived original source unchanged')
    require('pin-bcck-manifest', digest(PACKAGE / 'lake-manifest.json') ==
            base['bcck_manifest_sha256'], 'original BCCK Lake manifest')
    index = json.loads((ROOT / 'notes/shared/bcck-source-index.json').read_text())
    for companion in index['companions']:
        name = companion['path']
        require('original-file-' + name, digest(ROOT / name) == companion['sha256'],
                'matches the original source index, including the supplied bibliography and figure')
    manifest = json.loads((PACKAGE / 'lake-manifest.json').read_text())
    inherited = json.loads((ROOT / 'lean/lake-manifest.json').read_text())
    packages = {p['name']: p for p in manifest['packages']}
    pam = packages['pam']
    require('local-pam', pam['type'] == 'path' and pam['dir'] == '../lean' and
            pam.get('inherited') is False and pam.get('copy') is False, 'direct local dependency ../lean')
    for entry in inherited['packages']:
        actual = packages[entry['name']]
        require('dependency-' + entry['name'], actual.get('rev') == entry.get('rev') and
                actual.get('url') == entry.get('url'), 'revision and repository match PAM')
    audit = (PACKAGE / 'BCCK/AxiomAudit.lean').read_text()
    modules = sorted('BCCK.' + '.'.join(p.relative_to(PACKAGE / 'BCCK').with_suffix('').parts)
                     for p in (PACKAGE / 'BCCK').rglob('*.lean') if p != PACKAGE / 'BCCK/AxiomAudit.lean')
    modules.insert(0, 'BCCK')
    active = uncomment_lean(audit)
    imports = set()
    for raw in active.splitlines():
        line = raw.strip()
        if not line or line == 'module':
            continue
        if line.startswith(('import ', 'public import ')):
            imports.add(line)
        else:
            break  # Imports must occur in the actual module header, never a later string.
    for module in modules:
        require('audit-import-' + module, f'import all {module}' in imports,
                'all declarations, including private/generated, visible to actual environment audit')
    source = (ROOT / index['reviewed_source']).read_text().splitlines()
    require('index-source-hash', digest(ROOT / index['reviewed_source']) ==
            index['source_sha256'], 'source locators bind exact supplied source')
    ids = [record['id'] for record in index['records']]
    require('unique-source-locators', len(ids) == len(set(ids)), str(len(ids)))
    for record in index['records']:
        span = '\n'.join(source[record['start_line'] - 1:record['end_line']])
        require('locator-' + record['id'], span == record['exact_source'] and
                hashlib.sha256(span.encode()).hexdigest() == record['exact_source_sha256'],
                'exact source span; not a mathematical coverage certificate')
    inventory = json.loads((ROOT / 'notes/shared/bcck-assertions.json').read_text())
    require('assertion-source-hash', inventory['source_sha256'] == index['source_sha256'],
            'historical assertions retain the original indexed source')
    atoms = {atom['id']: atom for atom in inventory['atoms']}
    require('unique-assertion-ids', len(atoms) == len(inventory['atoms']), str(len(atoms)))
    expected_paragraphs = {record['id'] for record in index['records']
                           if re.fullmatch(r'P\d+', record['id'])}
    expected_statements = set(ids) - expected_paragraphs
    for name in ('paragraph_to_atoms', 'source_statement_display_to_atoms'):
        expected = expected_paragraphs if name == 'paragraph_to_atoms' else expected_statements
        require('exact-locator-set-' + name, set(inventory[name]) == expected,
                'every indexed locator joined once, with no unknown locator')
        for locator, entry in inventory[name].items():
            targets = entry['atom_ids'] if isinstance(entry, dict) else entry
            require('atom-join-' + locator, bool(targets) and all(t in atoms for t in targets),
                    'nonempty candidate source-to-atom join, not a semantic coverage certificate')
    def acyclic(graph):
        visiting, done = set(), set()
        def visit(node):
            if node in visiting or node not in graph:
                return False
            if node in done:
                return True
            visiting.add(node)
            if not all(visit(parent) for parent in graph[node]):
                return False
            visiting.remove(node)
            done.add(node)
            return True
        return all(visit(node) for node in graph)
    contracts = inventory['source_contracts']
    require('contract-inheritance', acyclic({key: [value['parent']] if value['parent'] else []
            for key, value in contracts.items()}), 'candidate inheritance is acyclic')
    stages = inventory['semantic_dependency_plan']['stages']
    require('dependency-stages', acyclic({stage['id']: stage['requires'] for stage in stages}),
            'candidate stage graph is acyclic; actual proof dependency fit reviewed separately')
    for atom in atoms.values():
        require('atom-contract-' + atom['id'], atom['contract']['parent_contract'] in contracts,
                'explicit valid source parent contract')
        if atom.get('lean_binding'):
            binding = atom['lean_binding']
            require('binding-name-' + atom['id'], binding['declaration'] in
                    atom['lean_declarations'], 'reviewed binding names actual declared targets')
            require('binding-source-' + atom['id'], digest(ROOT / binding['source_file']) ==
                    binding['source_sha256'], 'reviewed module source unchanged')
        verify_evidence_sources(ROOT, atom, require)
    original_paragraphs = {record['id']: (record['start_line'], record['end_line'])
                           for record in index['records'] if record['id'] in expected_paragraphs}
    revised_states = verify_revised(ROOT, inventory, atoms, source, original_paragraphs, require)
    report['revised_source_sha256'] = inventory['revised_reindex']['revised_sha256']
    report['revised_coverage'] = summarize_statuses(revised_states)
    if not options.preflight:
        tracked = sorted((PACKAGE / 'BCCK').rglob('*.lean'))
        tracked.extend([PACKAGE / 'BCCK.lean', PACKAGE / 'lake-manifest.json',
                        ROOT / 'lean/lake-manifest.json', ROOT / MANUSCRIPT, ROOT / BIBLIOGRAPHY,
                        ROOT / 'notes/shared/bcck-source-index.json', ROOT / 'notes/shared/bcck-assertions.json'])
        hashes = {path.relative_to(ROOT).as_posix(): digest(path) for path in tracked}
        report['input_hashes'] = hashes
        run('build', ['lake', '--rehash', 'build'], PACKAGE)
        run('axioms', ['lake', 'env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true',
                       'BCCK/AxiomAudit.lean'], PACKAGE,
            env={**os.environ, 'BCCK_AUDIT_FULL_TYPES': '0'})
        output = (OUT / 'axioms.log').read_text()
        report['owned_declarations'] = verify_audit(output, atoms, require)
        report['declaration_count'] = len(report['owned_declarations'])
        require('input-hashes-stable', all(digest(ROOT / path) == sha for path, sha in hashes.items()),
                'the checked sources and ledger stayed unchanged throughout verification')
    pending = report['revised_coverage']['pending_ids']
    if options.require_complete:
        require('complete-revised-coverage', not pending,
                f'{len(pending)} in-scope revised assertions still await review')
    report['passed'] = True
except (KeyError, OSError, RuntimeError, TypeError, ValueError) as exc:
    report['passed'] = False
    report['error'] = str(exc)
    print(str(exc), file=sys.stderr)
finally:
    report['finished_utc'] = datetime.now(timezone.utc).isoformat()
    (OUT / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
sys.exit(0 if report['passed'] else 1)

