#!/usr/bin/env python3
"""Verify the source-only release and its exact file hashes."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / 'RELEASE-MANIFEST.json'


def tracked_paths():
    entries = subprocess.check_output(['git', 'ls-files', '-z'], cwd=ROOT)
    return {os.fsdecode(name) for name in entries.split(b'\0') if name} - {MANIFEST.name}


def file_hash(name):
    relative = Path(name)
    path = ROOT / relative
    if relative.is_absolute() or '..' in relative.parts or path.resolve() != path:
        raise ValueError(f'Unsafe release path: {name}')
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--refresh', action='store_true',
                        help='regenerate the manifest from Git-tracked source files')
    options = parser.parse_args()
    try:
        if options.refresh:
            hashes = {name: file_hash(name) for name in sorted(tracked_paths())}
            MANIFEST.write_text(json.dumps({'sha256': hashes}, indent=2) + '\n')
        expected = json.loads(MANIFEST.read_text())['sha256']
        if (ROOT / '.git').exists():
            actual = tracked_paths()
            for name in sorted(expected.keys() - actual):
                print(f'Manifest entry outside the Git checkout: {name}')
            for name in sorted(actual - expected.keys()):
                print(f'Unlisted Git-tracked file: {name}')
            if actual != expected.keys():
                return 1
        for name, digest in expected.items():
            if file_hash(name) != digest:
                print(f'Changed release file: {name}')
                return 1
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f'Release manifest check failed: {error}')
        return 1
    print(f'Verified {len(expected):,} source release files.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
