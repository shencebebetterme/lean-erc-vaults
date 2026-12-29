#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lake build
lake env lean -DwarningAsError=true tests/Examples.lean
lake env lean -DwarningAsError=true tests/Audit.lean
lake env leanchecker Vault Main
for proof in examples/proofs/{admin,cancellation,epoch,execute,multi,quotes}.lean; do
  lake env lean -DwarningAsError=true "$proof"
done
python3 scripts/verify_accrual.py examples/accrual.json examples/accrual.evm.json examples/proofs/accrual.lean
python3 tests/test_cli.py
python3 tests/test_cancel.py
python3 tests/test_multi.py
python3 tests/test_accrual.py
python3 tests/test_accrual_evidence.py
python3 tests/test_custody.py
