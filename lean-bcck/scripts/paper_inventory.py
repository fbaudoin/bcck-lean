#!/usr/bin/env python3
"""Compute the local source-import closure of BCCK.Paper and check its endpoint index.

The closure is computed from actual module headers, not the historical PAM
handoff. External Mathlib imports are a boundary. This is a source inventory,
not a declaration-dependency graph or a semantic proof of manuscript coverage.
"""
from pathlib import Path
import argparse
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
ENTRY = ROOT / 'lean-bcck/BCCK/Paper.lean'


def module_imports(source):
    # Only examine actual module-header lines. Nested comments can precede or
    # separate imports; strings and comments in the proof body are irrelevant.
    result, depth = [], 0
    for raw in source.splitlines():
        active, i = [], 0
        while i < len(raw):
            pair = raw[i:i+2]
            if pair == '/-':
                depth += 1
                i += 2
            elif pair == '-/' and depth:
                depth -= 1
                i += 2
            elif depth:
                i += 1
            elif pair == '--':
                break
            else:
                active.append(raw[i])
                i += 1
        line = ''.join(active).strip()
        if not line or line in ('module', 'prelude'):
            continue
        match = re.fullmatch(r'(?:public\s+)?import\s+(?:all\s+)?(.+)', line)
        if not match:
            break
        result.extend(match[1].split())
    return result


def import_inventory(root):
    available = {}
    for path in sorted((root / 'lean-bcck/BCCK').rglob('*.lean')):
        rel = path.relative_to(root / 'lean-bcck').with_suffix('')
        if rel.parts[0] == 'BCCK':
            available['.'.join(rel.parts)] = path
    if (root / 'lean-bcck/BCCK.lean').is_file():
        available['BCCK'] = root / 'lean-bcck/BCCK.lean'
    for path in (root / 'lean/PAM').rglob('*.lean'):
        available['.'.join(path.relative_to(root/'lean').with_suffix('').parts)] = path
    visited, external = set(), set()
    def visit(name):
        if name in visited or name in external:
            return
        if name not in available:
            if name == 'BCCK' or name.startswith(('BCCK.', 'PAM.')) or name == 'PAM':
                raise ValueError(f'Missing local import: {name}')
            external.add(name)
            return
        visited.add(name)
        for dependency in module_imports(available[name].read_text()):
            visit(dependency)
    # The graph is shallow enough on the released code, but allow long chains.
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 10000))
    visit('BCCK.Paper')
    result = {}
    for prefix in ('BCCK', 'PAM'):
        all_modules = {name for name in available if name == prefix or name.startswith(prefix+'.')}
        reached = visited & all_modules
        result[prefix.lower()] = {'total': len(all_modules), 'reached': len(reached),
                                  'reached_modules': sorted(reached), 'outside_paper_closure': sorted(all_modules-reached)}
    return {'schema': 'bcck-paper-source-imports/v1', 'root': 'BCCK.Paper',
            'scope': 'Local source import headers, not elaborated declaration dependencies.',
            **result, 'external_import_roots': sorted(external)}


def check_endpoints(root, audited_names=None):
    endpoint_index = json.loads((root / 'docs/paper-endpoints.json').read_text())
    coverage = json.loads((root / 'docs/current-coverage.json').read_text())
    rows = {r['id']: r for r in coverage['assertions']}
    names = []
    for group in endpoint_index['groups']:
        ids = group['assertion_ids']
        if not ids or not group['declarations'] or any(rows[i]['status'] != 'lean' for i in ids):
            raise ValueError(f'Non-Lean or empty endpoint group: {group["id"]}')
        if group['label'] is not None:
            label = coverage['labels'][group['label']]
            if not set(ids) <= set(label['atom_ids']):
                raise ValueError(f'Endpoint group does not match the label: {group["id"]}')
        bound = {d for i in ids for d in rows[i]['declarations']}
        if not set(group['declarations']) <= bound:
            raise ValueError(f'Endpoint outside its current assertion bindings: {group["id"]}')
        names.extend(group['declarations'])
    source = (root / 'lean-bcck/BCCK/Paper.lean').read_text()
    checks = re.findall(r'^#check @(\S+)$', source, re.MULTILINE)
    axioms = re.findall(r'^#print axioms (\S+)$', source, re.MULTILINE)
    if checks != names or axioms != names:
        raise ValueError('Paper entry point and endpoint index disagree')
    if audited_names is not None and not set(names) <= audited_names:
        raise ValueError('A paper endpoint is missing from the actual recursive axiom audit')
    return {'groups': len(endpoint_index['groups']), 'declarations': sorted(set(names))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--audit-log', type=Path)
    args = parser.parse_args()
    names = None
    if args.audit_log:
        names = set(re.findall(r'^BCCK_DECLARATION (\S+) OWNER ', args.audit_log.read_text(), re.MULTILINE))
        if not names:
            raise SystemExit('No declaration records in actual axiom audit')
    data = import_inventory(ROOT)
    data['endpoints'] = check_endpoints(ROOT, names)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(data, indent=2) + '\n')
    print('Paper source closure:', {k: (data[k]['reached'], data[k]['total']) for k in ('bcck','pam')})


if __name__ == '__main__':
    main()
