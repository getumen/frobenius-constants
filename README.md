# Finite-precision constants of polynomial Frobenius lifts

An unrefereed research draft about which polynomials can satisfy
`Φ(F) ≡ F^p (mod p^k)` and how the answer changes as the required precision increases.

[Read the manuscript (PDF)](paper/frobenius-constants.pdf) · [LaTeX source](paper/frobenius-constants.tex)

## Results in the manuscript

- A power-reflection law relating solutions at successive precisions.
- A description and a sharp rank bound for the associated finite abelian groups.
- A diagonal family realizing independently prescribed finite or unbounded cyclic lengths.

The manuscript distinguishes these statements from the classical divided Frobenius and Witt-vector constructions. No priority claim is made. Generative AI contributed to the arguments, drafting, literature discovery, and verification; see the disclosure in the manuscript.

## Reproducing the checks

The [Lean files](ArithmeticJet.lean) use Lean and Mathlib v4.24.0. They verify the standard polynomial classification and its uniqueness, together with a [correction lemma and a nonstandard example](NonstandardLift.lean). They do **not** formalize the new general tower or diagonal realization theorem.

```sh
lake update
lake exe cache get
lake env lean ArithmeticJet.lean
lake env lean NonstandardLift.lean
python3 verify_diagonal.py
```

The Python check uses the standard library only. It compares the coefficientwise lifting procedure with the predicted classification in six small cases; see [the expected output](verification-results.txt).

## 日本語

整数の微分に由来するフロベニウスの合同式を、精度を上げながら調べた未査読の研究ノートです。どの段階まで解が残るかを分類し、変数ごとにその段階を変えられる例を構成しています。

