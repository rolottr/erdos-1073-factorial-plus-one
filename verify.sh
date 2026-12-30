#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

sha256sum --strict -c SHA256SUMS
python3 scripts/audit.py source
rm -rf .lake/build
lake build Support
for module in Support; do
    lake env leanchecker "$module"
    echo "Kernel replay passed for $module"
done
python3 scripts/audit.py axioms

cp gate0/support/verify.py "$work/verify.py"
python3 "$work/verify.py"
cmp gate0/support/constants.json "$work/constants.json"
rc=0
python3 "$work/verify.py" --self-test planted 2>"$work/fault" || rc=$?
test "$rc" -eq 10
grep -Fx 'VIOLATION: clipped surplus across occupied rows' "$work/fault"
python3 "$work/verify.py" --self-test control
python3 gate0/counts/verify.py --write-constants "$work/counts.json"
cmp gate0/counts/constants.json "$work/counts.json"
python3 gate0/counts/verify.py --self-test
sha256sum --strict --quiet -c SHA256SUMS
echo "Verification passed"
