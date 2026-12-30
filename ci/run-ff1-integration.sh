#!/bin/sh
# The integration tests (generational/ocaml-integration/tests: `make test`,
# bytecode, and `make test-native`) with VERGC_FF=1, in the major mode
# VERGC_MAJOR gives (stw if unset).  The default is VERGC_FF=0; this runs the
# first-fit collector driven through the verified FFGen/FFRt wrappers
# (design doc §18.31, route D).
#
#   make -C generational/ocaml-integration setup     (once)
#   VERGC_MAJOR=incremental sh ci/run-ff1-integration.sh [LOGDIR]
#   VERGC_ALLOC=pages sh ci/run-ff1-integration.sh [LOGDIR]
#
# With VERGC_ALLOC=pages it runs them on the pages allocator instead, with
# VERGC_FF unset (the two cannot be combined) and no expected failures.
#
# Each target runs under `make -i`, so a test refused with VERGC_FF=1 does
# not stop the rest; ci/check_ff1_integration.py then requires that the only
# failures are those in ci/expected-failures-ff1.txt, each with its refusal
# message.  Logs: LOGDIR/{ff1,pages}-<target>.log (default: the current directory).
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
logdir=${1:-.}
mkdir -p "$logdir"
if [ "${VERGC_ALLOC:-}" = pages ]; then
  unset VERGC_FF
  gc=pages desc=VERGC_ALLOC=pages expected=/dev/null
else
  export VERGC_FF=1
  gc=ff1 desc=VERGC_FF=1 expected=$root/ci/expected-failures-ff1.txt
fi
echo "$desc integration tests, VERGC_MAJOR=${VERGC_MAJOR:-stw}"
status=0
for target in test test-native; do
  log="$logdir/$gc-$target.log"
  make -i -C "$root/generational/ocaml-integration/tests" "$target" > "$log" 2>&1
  python3 "$root/ci/check_ff1_integration.py" --target "$target" --log "$log" \
    --expected "$expected" || status=1
done
exit $status
