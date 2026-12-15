#!/usr/bin/env bash
set -euo pipefail
status=0
output="$(lake env lean --stdin <<'LEAN'
import FinitePrecisionChecks
import FullDiagonalCyclic
import FullDiagonalClassification
import PolynomialDegreeClasses
import FullDiagonalLimit
import FullTowerBounds
import TowerCyclicExistence
import DeterminantCoefficient
import DeterminantPublic
import FirstLayerSwapExample
import PaperDescent
open ArithmeticJet.LocalizedModel
#print axioms polynomial_frobenius_power_reflection
#print axioms localized_iterated_power_reflection
#print axioms localized_reflection_subgroups
#print axioms all_residue_powers_survive
#print axioms localized_zero_only
#print axioms polynomial_zero_only
#print axioms polynomial_descent
#print axioms ArithmeticJet.FirstLayer.rational_first_layer_iff
#print axioms ArithmeticJet.FirstLayer.paper_first_layer_dimension
#print axioms ArithmeticJet.Determinant.firstLayer_det_coeff
#print axioms ArithmeticJet.Determinant.paper_determinant_support
#print axioms ArithmeticJet.Determinant.paper_first_layer_finite_linear_reconstruction
#print axioms ArithmeticJet.Determinant.paper_determinant_prime_field_reconstruction
#print axioms paper_exact_range
#print axioms paper_shift_injective
#print axioms paper_lower_surjective
#print axioms paper_torsionEquiv
#print axioms ArithmeticJet.FirstLayer.paper_Q_finite_bounds
#print axioms ArithmeticJet.FirstLayer.paper_cyclic_factors
#print axioms rational_diagonal_exact_positive
#print axioms paper_diagonal_cyclic_equiv
#print axioms diagQStep_is_shift
#print axioms paper_diagonal_direct_limit
#print axioms ArithmeticJet.FirstLayer.paper_swap_tower_trivial
#print axioms card_boundedPolynomialSolutionClasses
LEAN
)" || status=$?
printf '%s\n' "$output"
if [ "$status" -ne 0 ]; then exit "$status"; fi
python3 -c '
import re, sys
out = sys.stdin.read()
reports = re.findall(r"depends on axioms:\s*\[([^]]*)\]", out)
assert len(reports) == 25, str(len(reports)) + " axiom reports, expected 25"
allowed = {"propext", "Classical.choice", "Quot.sound"}
for report in reports:
    assert {s.strip() for s in report.split(",")} <= allowed, report
' <<<"$output"
