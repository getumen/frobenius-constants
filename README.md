# Finite-precision constants of polynomial Frobenius lifts

An unrefereed research draft about the congruence
`Φ(F) ≡ F^p (mod p^k)` and how its solutions change with precision.

[Read the manuscript (PDF)](paper/frobenius-constants.pdf) · [LaTeX source](paper/frobenius-constants.tex) · [Verification log](verification.log)

## Lean verification

The Lean sources use Lean and Mathlib v4.24.0. The principal checked
statements are:

| Result | Source |
| --- | --- |
| Arbitrary-precision power reflection and polynomial descent | [PaperReflection](PaperReflection.lean), [PaperDescent](PaperDescent.lean) |
| First-layer criterion, rank bound, and determinant-based finite linear system | [FirstLayerPaper](FirstLayerPaper.lean), [FirstLayerQuotient](FirstLayerQuotient.lean), [DeterminantPublic](DeterminantPublic.lean) |
| Exact sequences, torsion, cardinalities and cyclic multiplicities | [PaperTower](PaperTower.lean), [FullTowerBounds](FullTowerBounds.lean), [TowerCyclicExistence](TowerCyclicExistence.lean) |
| Diagonal rational classification and cyclic group decomposition | [FullDiagonalClassification](FullDiagonalClassification.lean), [FullDiagonalCyclic](FullDiagonalCyclic.lean) |
| Diagonal direct limit and transition maps | [FullDiagonalLimit](FullDiagonalLimit.lean) |
| Degree-bounded enumeration | [PolynomialDegreeClasses](PolynomialDegreeClasses.lean) |

Install Elan and Git, then run:

```sh
bash import-cache.sh
lake build
bash verify-main.sh
python3 verify_diagonal.py
```

See [the manuscript-to-Lean index](PROOF_MAP.md) for the full verification map.

The proof audit checks the Lean axiom reports; the principal declarations
use only `propext`, `Classical.choice`, and `Quot.sound`.
The independent Python script checks six small cases against the
[expected output](verification-results.txt).

The manuscript distinguishes these results from the classical divided Frobenius
and Witt-vector constructions. No priority claim is made. Generative AI
contributed to the arguments, drafting, literature discovery, and verification;
see the manuscript disclosure. Formal verification is not peer review.

## 日本語

整数の微分に由来するフロベニウスの合同式を、精度を上げながら調べた未査読の研究ノートです。
どの段階まで解が残るかを分類し、変数ごとにその段階を変えられる例を構成しています。
