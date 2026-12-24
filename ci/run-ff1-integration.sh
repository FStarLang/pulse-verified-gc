#!/bin/sh
# The integration tests (generational/ocaml-integration/tests: `make test`,
# bytecode, and `make test-native`) with VERGC_FF=1, in the major mode
# VERGC_MAJOR gives (stw if unset).  The default is VERGC_FF=0; this runs the
# first-fit collector driven through the verified FFGen/FFRt wrappers
# (design doc §18.31, route D).
#
#   make -C generational/ocaml-integration setup     (once)
#   VERGC_MAJOR=incremental sh ci/run-ff1-integration.sh [LOGDIR]
#
# Each target runs under `make -i`, so a test refused with VERGC_FF=1 does
# not stop the rest; ci/check_ff1_integration.py then requires that the only
# failures are those in ci/expected-failures-ff1.txt, each with its refusal
# message.  Logs: LOGDIR/ff1-<target>.log (default: the current directory).
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
logdir=${1:-.}
mkdir -p "$logdir"
export VERGC_FF=1
echo "VERGC_FF=1 integration tests, VERGC_MAJOR=${VERGC_MAJOR:-stw}"
status=0
for target in test test-native; do
  log="$logdir/ff1-$target.log"
  make -i -C "$root/generational/ocaml-integration/tests" "$target" > "$log" 2>&1
  python3 "$root/ci/check_ff1_integration.py" --target "$target" --log "$log" \
    --expected "$root/ci/expected-failures-ff1.txt" || status=1
done
exit $status
