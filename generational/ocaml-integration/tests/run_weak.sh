#!/bin/sh
# A weak-array or ephemeron test: they are supported stop-the-world only.
#
#   run_weak.sh NAME 'STOCK COMMAND' 'VERIFIED COMMAND'
#
# VERGC_MAJOR=stw (the default): a differential run (run_differential.sh).
# VERGC_MAJOR=incremental: the verified runtime must refuse the first
# Weak.create with its fatal error (runtime/weak.c, runtime_gen.patch).
set -eu
name=$1; verified=$3
mode=${VERGC_MAJOR:-${VERGC_SWEEP:-stw}}
if [ "$mode" != incremental ]; then
  exec ./run_differential.sh "$@"
fi
err=${TMPDIR:-/tmp}/vergc-weak.$$
trap 'rm -f "$err"' EXIT
echo "--- $name (VERGC_MAJOR=incremental: Weak.create must be refused)"
if env VERGC_MAJOR=incremental sh -c "$verified" > /dev/null 2> "$err"; then
  echo "FAIL: $name ran under VERGC_MAJOR=incremental" >&2
  exit 1
fi
if ! grep -q "not supported with VERGC_MAJOR=incremental" "$err"; then
  cat "$err"
  echo "FAIL: $name did not fail with the weak-array guard" >&2
  exit 1
fi
echo "refused, as expected"
