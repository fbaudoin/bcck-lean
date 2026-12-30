#!/usr/bin/env python3
"""Generate and validate the reader-facing coverage inventory.

The assertion ledger is authoritative. This projection keeps, for each assertion, its status,
location, declarations and written correspondence. It neither changes a disposition nor
asserts semantic equivalence from a source hash or declaration name.
"""
from collections import Counter
from pathlib import Path
import argparse
import json
from revised_verification import revised_status

ROOT = Path(__file__).resolve().parents[2]
LEDGER = ROOT / 'notes/shared/bcck-assertions.json'
CURRENT = ROOT / 'docs/current-coverage.json'


def project(inventory):
    revision = inventory['revised_reindex']
    rows = []
    for atom in inventory['atoms']:
        review = atom.get('revised_review', {})
        doc = atom.get('documentary_review', {})
        binding = atom.get('lean_binding', {})
        if review:
            correspondence = review['correspondence']
        elif binding:
            correspondence = ' '.join(filter(None, (binding['hypothesis_correspondence'],
                                                    binding.get('quantifier_correspondence'))))
        else:
            correspondence = doc['scope']
        status = revised_status(atom)
        row = {
            'id': atom['id'], 'claim': atom['claim'],
            'classification': atom['classification'], 'status': status,
            'source_spans': [
                {key: occurrence['revised_source'][key] for key in ('start_line', 'end_line', 'span_sha256')}
                for occurrence in atom['source_occurrences']],
            'declarations': sorted(set(review.get('declarations', atom['lean_declarations']))),
            'correspondence': correspondence,
        }
        if 'disposition' in doc and not review:
            row['documentary_disposition'] = doc['disposition']
        for key in ('references', 'related_atoms'):
            if key in review:
                row[key] = review[key]
        rows.append(row)
    completion = inventory['revised_completion']
    counts = dict(sorted(Counter(row['status'] for row in rows).items()))
    expected = {'lean': completion['reviewed_lean_assertions'],
                'documentary': completion['reviewed_documentary_assertions'],
                'excluded': completion['excluded_simulation_and_figure_assertions'],
                'superseded': completion['superseded_original_assertions'],
                'pending': completion['pending_in_scope_assertions']}
    if any(counts.get(k, 0) != n for k, n in expected.items()):
        raise ValueError('Current dispositions disagree with the revised completion record')
    return {
        'schema': 'bcck-current-coverage/v1',
        'description': 'Projection of the assertion ledger. Correspondences are written review judgements, not a mechanical certificate.',
        'source': revision['file'], 'source_sha256': revision['revised_sha256'],
        'bibliography_sha256': revision['bibliography_sha256'],
        'scope': inventory['revised_scope'], 'limitations': inventory['limitations'],
        'counts': counts,
        'labels': revision['labels'], 'assertions': rows,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--refresh', action='store_true', help='regenerate the checked-in projection')
    args = parser.parse_args()
    generated = project(json.loads(LEDGER.read_text()))
    if args.refresh:
        CURRENT.write_text(json.dumps(generated, ensure_ascii=False, indent=2) + '\n')
    elif json.loads(CURRENT.read_text()) != generated:
        raise SystemExit('Current ledger is stale; run export_coverage.py --refresh and inspect the diff')
    print(f"Current coverage: {len(generated['assertions'])} assertions; {len(generated['labels'])} active labels; {generated['counts']}")


if __name__ == '__main__':
    main()
