#!/usr/bin/env python3
"""Check a VERGC_FF=1 integration-test log against ci/expected-failures-ff1.txt.

    check_ff1_integration.py --target test --log test.log \
        --expected ci/expected-failures-ff1.txt

The log is `make -i <target>` in generational/ocaml-integration/tests, stdout
and stderr together (ci/run-ff1-integration.sh).  `-i` keeps make going after
a failing line, so every test runs; this script then decides:
  - each failure make reports, and each "Fatal error:" line, must be an
    expected one: the test whose "--- " header precedes it, with the refusal
    line listed for it;
  - each expected entry for the target must have happened (a stale entry
    fails, so that the list stays exact);
  - the target must have run to its last line (its "passed" banner).
Exit 0 if all hold, 1 otherwise.
"""
import argparse
import re
import sys

MAKE_FAIL = re.compile(r"^g?make(\[\d+\])?: (\*\*\* )?\[")
BANNER = {"test": "=== All smoke tests passed ===",
          "test-native": "=== All native smoke tests passed ==="}


def header_name(line):
    # "--- no_scan (verified generational GC) ---", "--- binarytrees ---",
    # "--- explicit_major.native (VERGC_MAJOR=stw)" (run_differential.sh)
    rest = line[4:].strip()
    return re.split(r"[\s(]", rest, 1)[0].rstrip("-") or rest


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--target", required=True)
    ap.add_argument("--log", required=True)
    ap.add_argument("--expected", required=True)
    a = ap.parse_args()

    expected = []
    for raw in open(a.expected):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        target, test, msg = [f.strip() for f in line.split(" | ", 2)]
        if target == a.target:
            expected.append((test, msg))

    current = None
    fatals, fails, banner = [], [], False
    with open(a.log, errors="replace") as f:
        for n, raw in enumerate(f, 1):
            line = raw.rstrip("\n")
            if line.startswith("--- "):
                current = header_name(line)
            elif line.startswith("Fatal error:"):
                fatals.append((current, line.strip(), n))
            elif MAKE_FAIL.match(line) or line.startswith("FAIL"):
                fails.append((current, line.strip(), n))
            if BANNER.get(a.target, "\0") in line:
                banner = True

    ok = True
    seen = set()
    for test, msg, n in fatals:
        if (test, msg) in expected:
            seen.add((test, msg))
            print(f"expected: {a.target}: {test}: {msg}")
        else:
            ok = False
            print(f"UNEXPECTED fatal error at line {n}, in {test}: {msg}")
    exp_tests = {t for t, _ in seen}
    for test, msg, n in fails:
        if test not in exp_tests:
            ok = False
            print(f"UNEXPECTED failure at line {n}, in {test}: {msg}")
    for test, msg in expected:
        if (test, msg) not in seen:
            ok = False
            print(f"STALE expected failure (it did not happen): {a.target}: {test}: {msg}")
    if not banner:
        ok = False
        print(f"{a.target} did not run to its end (no '{BANNER.get(a.target)}')")
    print(f"{a.target}: {len(fatals)} refusal(s), {len(fails)} make failure line(s): "
          f"{'OK' if ok else 'FAILED'}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
