# Manuscript-to-Lean verification index

The types use Mathlib v4.24.0. In the group tower, Lean's index `n`
corresponds to precision `k = n + 1`. The residue field of the localization
is identified with the fraction field of the multivariable polynomial ring
over `ZMod p`. In the diagonal family an inactive coordinate represents
the manuscript's infinite parameter. Products of cyclic groups stand for
the equivalent finite direct sums; additive and multiplicative notation are
transported explicitly at the direct limit.

| Manuscript statement | Lean files and declarations |
| --- | --- |
| Precision gain, uniqueness and obstruction (including the characteristic-two term) | `TowerReflection.lean`: `gain`, `uniqueness`, `correction`, `normalized_power` |
| Local model, polynomial descent and zero residue | `LocalizedModel.lean`: `residueFieldEquiv`, `localizedLift_residue`; `PaperDescent.lean`: `polynomial_descent`; `FinitePrecisionChecks.lean`: `localized_zero_only`, `polynomial_zero_only` |
| Power reflection and universal powers | `PaperReflection.lean`: `polynomial_frobenius_power_reflection`, `localized_iterated_power_reflection`; `FinitePrecisionChecks.lean`: `localized_reflection_subgroups`, `all_residue_powers_survive` |
| First-layer logarithmic-derivative criterion, injectivity and dimension | `FirstLayerPaper.lean`: `rational_first_layer_iff`; `FirstLayerQuotient.lean`: `quotientDlog_injective`, `paper_first_layer_dimension` |
| Determinant criterion, finite reconstruction and swap example | `DeterminantCoefficient.lean`: `firstLayer_det_coeff`; `DeterminantSpan.lean`: `paper_determinant_support`; `DeterminantLinearSystem.lean`: `paper_first_layer_finite_linear_reconstruction`; `DeterminantPublic.lean`: `paper_determinant_prime_field_reconstruction`; `FirstLayerSwapExample.lean`: `paper_swap_tower_trivial` |
| Tower exact sequences and torsion | `PaperTower.lean`: `paper_shift_injective`, `paper_exact_range`, `paper_lower_surjective`, `paper_torsionEquiv` |
| Tower finiteness, bounds and number of cyclic factors of each size | `FullTowerBounds.lean`: `paper_Q_card`, `paper_Q_finite_bounds`; `TowerCyclicExistence.lean`: `paper_cyclic_factors` |
| Diagonal bounded normal form and cyclic decomposition | `FullDiagonalClassification.lean`: `rational_diagonal_exact_positive`; `FullDiagonalCyclic.lean`: `paper_diagonal_cyclic_equiv` |
| Power transitions and direct-limit factors | `FullDiagonalLimit.lean`: `diagQStep_is_shift`, `paper_diagonal_direct_limit` |
| Standard and diagonal polynomial forms and degree-bounded count, including zero | `ArithmeticJet.lean`: `padic_classification_fin`; `PolynomialDegreeClasses.lean`: `polynomialDiagonalClassRedEquiv`, `card_boundedPolynomialSolutionClasses`. The standard lift is the all-inactive case of the latter two. |

The determinant result certifies mathematical reconstruction from irreducible
factors. It does not claim to implement a polynomial factorization program.
Run `bash verify-main.sh` after a successful `lake build` for axiom reports.
