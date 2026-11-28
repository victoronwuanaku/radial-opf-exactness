#!/bin/bash
# Check a submission on a machine with Lean installed, without the containers.
# Usage: authoring/check_local.sh [path/to/Submission.lean] [--comparator]
# With no path, the reference proof in solution/ is checked.
# The work happens in a fresh temporary folder. The repository is not changed.
# This runs no sandbox. Use the verifier container to judge untrusted code.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SUB="$ROOT/solution/Submission.lean"
MODE=""
for arg in "$@"; do
  if [ "$arg" = "--comparator" ]; then MODE="--comparator"; else SUB="$arg"; fi
done
WORK="$(mktemp -d "${TMPDIR:-/tmp}/radial-opf-check.XXXXXX")"
echo "work folder: $WORK"

cp -R "$ROOT/tests/project/." "$WORK/"
cp "$SUB" "$WORK/RadialOpf/Submission.lean"
cp "$ROOT/tests/Challenge.lean" "$ROOT/tests/CheckedSubmission.lean" "$ROOT/tests/comparator.json" "$WORK/"
printf '\n[[lean_lib]]\nname = "Challenge"\n\n[[lean_lib]]\nname = "CheckedSubmission"\n' >> "$WORK/lakefile.toml"
# Reuse an existing Mathlib build when one is next to the agent project.
if [ -d "$ROOT/environment/project/.lake/packages" ]; then
  mkdir -p "$WORK/.lake"
  cp -Rc "$ROOT/environment/project/.lake/packages" "$WORK/.lake/packages" 2>/dev/null \
    || cp -R "$ROOT/environment/project/.lake/packages" "$WORK/.lake/packages"
fi

cd "$WORK"
[ -d .lake/packages ] || lake exe cache get

echo "== source scan =="
python3 - "$ROOT/tests/test_verify.py" "$WORK/RadialOpf/Submission.lean" <<'PY'
import importlib.util, pathlib, sys
spec = importlib.util.spec_from_file_location("test_verify", sys.argv[1])
tv = importlib.util.module_from_spec(spec); spec.loader.exec_module(tv)
tv.SUBMISSION = pathlib.Path(sys.argv[2])
tv.test_submission_present(); tv.test_no_banned_exploit_syntax()
print("source scan: pass")
PY

echo "== build, statement and axioms =="
lake build CheckedSubmission
cat > Axioms.lean <<'LEAN'
import CheckedSubmission
#print axioms RadialOpfVerifier.checkedSubmission
LEAN
lake env lean Axioms.lean | tee axioms.txt
python3 - axioms.txt <<'PY' || { echo "RESULT: FAIL (axioms)"; exit 1; }
import re, sys
text = open(sys.argv[1]).read()
allowed = {"propext", "Classical.choice", "Quot.sound"}
if "does not depend on any axioms" in text:
    sys.exit(0)
found = re.search(r"depends on axioms: \[(.*?)\]", text, re.S)
names = {x.strip() for x in found.group(1).split(",")} if found else {"<none reported>"}
sys.exit(0 if names <= allowed else 1)
PY

if [ "$MODE" = "--comparator" ]; then
  echo "== lake comparator, sandbox off =="
  lake comparator --inadvisably-no-sandbox
fi
echo "RESULT: PASS"
