#!/usr/bin/env bash
# Verification of the formalization.  Run from anywhere:  scripts/verify.sh
#
#   1. builds the whole library (every module is imported by CategoricalSchurWeyl.lean);
#   2. checks that the sources contain no `sorry`, no `axiom` declaration, no `native_decide`;
#   3. runs `#print axioms` on every result of the table of contents (test/Axioms.lean) and
#      checks that only the three standard axioms of Lean/Mathlib occur
#      (propext, Classical.choice, Quot.sound), that every declaration of `CatSW.Main` is
#      covered, and that the output agrees with docs/verification/axioms.txt;
#   4. compiles the audit tests in test/audit/ (sanity checks of the definitions, the content
#      of the external hypothesis, and the list of results that use it).
#
# Exit code 0 means that all checks passed.
set -euo pipefail
cd "$(dirname "$0")/.."

LEAN="lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false"
OUT="$(mktemp -d)"
fail() { echo "FAILED: $*" >&2; exit 1; }

# every axiom reported by `#print axioms` in the given output must be one of the standard three
check_axioms() {
  local bad
  bad="$(grep 'depends on axioms' "$1" \
          | sed -e 's/.*depends on axioms: \[//' -e 's/\]$//' | tr ',' '\n' | sed 's/^ *//' \
          | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)"
  [ -z "$bad" ] || fail "non-standard axioms in $1: $bad"
}

echo "== 1. lake build"
lake build

echo "== 2. forbidden constructs in the sources"
if grep -rnE '\bsorry\b|\bsorryAx\b|native_decide|implemented_by|^[[:space:]]*(private |protected )?axiom[[:space:]]|^[[:space:]]*unsafe[[:space:]]' \
     --include='*.lean' CategoricalSchurWeyl CategoricalSchurWeyl.lean; then
  fail "forbidden construct found in the sources"
fi
echo "none"

echo "== 3. axioms of the results"
$LEAN test/Axioms.lean > "$OUT/axioms.txt" 2>&1 || { cat "$OUT/axioms.txt"; fail "test/Axioms.lean does not compile"; }
check_axioms "$OUT/axioms.txt"
total="$(grep -cE "depends on axioms|does not depend on any axioms" "$OUT/axioms.txt")"
main_decls="$(sed -n 's/.*number of declarations in namespace CatSW.Main: \([0-9]*\).*/\1/p' "$OUT/axioms.txt")"
main_printed="$(grep -cE "^'CatSW\.Main\..*' (depends on axioms|does not depend on any axioms)" "$OUT/axioms.txt")"
[ -n "$main_decls" ] || fail "could not read the number of declarations of CatSW.Main"
[ "$main_decls" = "$main_printed" ] || fail "CatSW.Main has $main_decls declarations but $main_printed were checked"
diff -u docs/verification/axioms.txt "$OUT/axioms.txt" > "$OUT/axioms.diff" \
  || { cat "$OUT/axioms.diff"; fail "output differs from docs/verification/axioms.txt"; }
echo "$total declarations checked ($main_decls of CatSW.Main, all of them): only propext, Classical.choice, Quot.sound"

echo "== 4. audit tests"
for f in test/audit/*.lean; do
  name="$(basename "$f" .lean)"
  $LEAN "$f" > "$OUT/$name.txt" 2>&1 || { cat "$OUT/$name.txt"; fail "$f does not compile"; }
  check_axioms "$OUT/$name.txt"
  echo "$f: ok"
done
diff -u docs/verification/abe_usage.txt "$OUT/AbeUsage.txt" > "$OUT/abe.diff" \
  || { cat "$OUT/abe.diff"; fail "output of test/audit/AbeUsage.lean differs from docs/verification/abe_usage.txt"; }
echo "results using Abe's theorem: as listed in docs/verification/abe_usage.txt"

echo "== 5. links of the guide"
python3 scripts/check_guide_links.py

echo
echo "ALL CHECKS PASSED"
