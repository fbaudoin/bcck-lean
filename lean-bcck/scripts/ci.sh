#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/../.."
report_dir=${1:-build/lean-bcck/ci}

python3 -B check-release.py
python3 -B -m unittest discover -s lean-bcck/scripts
python3 -B lean-bcck/scripts/export_coverage.py
python3 -B lean-bcck/scripts/paper_inventory.py --output "$report_dir/preflight/paper-imports.json"
python3 -B lean-bcck/scripts/verify.py --preflight --require-complete \
    --output-dir "$report_dir/preflight"

(
    cd lean-bcck
    lake --version
    lake exe cache get
)

python3 -B lean-bcck/scripts/verify.py --require-complete \
    --output-dir "$report_dir/full"

python3 -B lean-bcck/scripts/paper_inventory.py \
    --audit-log "$report_dir/full/axioms.log" \
    --output "$report_dir/full/paper-imports.json"
(
    cd lean-bcck
    lake env lean -DautoImplicit=false -DwarningAsError=true BCCK/Paper.lean
) > "$report_dir/full/paper-signatures.log" 2>&1
printf 'paper-signatures: PASS\n'
python3 -B check-release.py
