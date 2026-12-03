#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/../.."
report_dir=${1:-build/lean-bcck/ci}

python3 -B check-release.py
python3 -B -m unittest discover -s lean-bcck/scripts
python3 -B lean-bcck/scripts/verify.py --preflight --require-complete \
    --output-dir "$report_dir/preflight"

(
    cd lean-bcck
    lake --version
    lake exe cache get
)

python3 -B lean-bcck/scripts/verify.py --require-complete \
    --output-dir "$report_dir/full"
