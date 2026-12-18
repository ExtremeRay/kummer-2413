#!/usr/bin/env bash
# Fast local checks. Run verify-comparator.sh separately for proof replay.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake build Challenge Solution Kummer2413.CurveLemma
lake env lean --stdin <<'LEAN'
module
import Solution
import Kummer2413.CurveLemma
/-- info: 'Kummer.theorem_2_4_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kummer.theorem_2_4_13
/-- info: 'Kummer.curveNonvanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kummer.curveNonvanishing
LEAN
echo 'Theorem 2.4.13 and the curve lemma checked with exactly propext, Classical.choice and Quot.sound.'
