import CoordinateRational
import RationalReduction

namespace ArithmeticJet.LocalizedModel
open MvPolynomial ArithmeticJet.Diagonal

/-- Order at zero of a product of powers of nonzero polynomials. -/
private theorem trailing_pow {B : Type*} [CommRing B] [IsDomain B]
    {P : Polynomial B} (hP : P ≠ 0) (n : ℕ) :
    (P^n).natTrailingDegree = n * P.natTrailingDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Polynomial.natTrailingDegree_mul (pow_ne_zero n hP) hP,
      ih, Nat.succ_mul]

private theorem trailing_prod {B ι : Type*} [CommRing B] [IsDomain B]
    (s : Finset ι) (f : ι → Polynomial B) (hf : ∀ i, f i ≠ 0) :
    (∏ i ∈ s, f i).natTrailingDegree = ∑ i ∈ s, (f i).natTrailingDegree := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      Polynomial.natTrailingDegree_mul (hf j) (Finset.prod_ne_zero_iff.mpr fun i _ => hf i), ih]

private theorem trailing_split_prod {B σ : Type*} [CommRing B] [IsDomain B]
    [Fintype σ] [DecidableEq σ] (i : σ) (a : σ → ℕ) :
    (splitCoordinate i (∏ j, (X j : MvPolynomial σ B)^a j)).natTrailingDegree = a i := by
  rw [map_prod, trailing_prod]
  · simp only [map_pow]
    rw [Finset.sum_eq_single i]
    · rw [splitCoordinate_X, Polynomial.natTrailingDegree_X_pow]
    · intro j _ hj
      rw [splitCoordinate_X_other i j hj, ← Polynomial.C_pow, Polynomial.natTrailingDegree_C]
    · simp
  · intro j
    exact (map_ne_zero_iff _ (splitCoordinate i).injective).mpr (pow_ne_zero _ (X_ne_zero j))

/-- Two coordinate monomials that differ by a qth power in a rational function
field have the same coordinate exponents modulo q. -/
theorem fraction_monomial_eq_mod {B σ : Type*} [CommRing B] [IsDomain B] [Fintype σ]
    (q : ℕ) (a b : σ → ℕ)
    (U V : (FractionRing (MvPolynomial σ B))ˣ)
    (he : (algebraMap _ _ (∏ j, (X j : MvPolynomial σ B)^a j)) * (U : FractionRing (MvPolynomial σ B)) ^ q =
      (algebraMap _ _ (∏ j, (X j : MvPolynomial σ B)^b j)) * (V : FractionRing (MvPolynomial σ B)) ^ q) :
    ∀ i, a i % q = b i % q := by
  classical
  let L := FractionRing (MvPolynomial σ B)
  let ι := algebraMap (MvPolynomial σ B) L
  let A : MvPolynomial σ B := ∏ j, X j ^ a j
  let D : MvPolynomial σ B := ∏ j, X j ^ b j
  change ι A * (U : L)^q = ι D * (V : L)^q at he
  obtain ⟨N, M, hM, hdiv⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ B)
    ((V : L) / (U : L))
  change ι N / ι M = (V : L) / (U : L) at hdiv
  have hN : N ≠ 0 := by
    intro h
    rw [h, map_zero, zero_div] at hdiv
    exact (div_ne_zero V.ne_zero U.ne_zero) hdiv.symm
  have hM' : M ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hM
  have hι := IsFractionRing.injective (MvPolynomial σ B) L
  have hP : ι M ≠ 0 := (map_ne_zero_iff _ hι).mpr hM'
  have hs : ι N * (U : L) = (V : L) * ι M :=
    (div_eq_div_iff hP U.ne_zero).mp hdiv
  have hs' := congrArg (fun t : L => t^q) hs
  simp only [mul_pow] at hs'
  have he' : A * M^q = D * N^q := by
    apply hι
    simp only [map_mul, map_pow]
    apply mul_right_cancel₀ (pow_ne_zero q U.ne_zero)
    calc
      _ = (ι A * (U : L)^q) * ι M^q := by ring
      _ = (ι D * (V : L)^q) * ι M^q := by rw [he]
      _ = _ := by rw [mul_assoc, ← hs', ← mul_assoc]
  intro i
  have hA : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (X_ne_zero j)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (X_ne_zero j)
  have H := congrArg (fun P : MvPolynomial σ B => (splitCoordinate i P).natTrailingDegree) he'
  simp only [map_mul,map_pow] at H
  rw [Polynomial.natTrailingDegree_mul ((map_ne_zero_iff _ (splitCoordinate i).injective).mpr hA) (pow_ne_zero _ ((map_ne_zero_iff _ (splitCoordinate i).injective).mpr hM')),
    Polynomial.natTrailingDegree_mul ((map_ne_zero_iff _ (splitCoordinate i).injective).mpr hD) (pow_ne_zero _ ((map_ne_zero_iff _ (splitCoordinate i).injective).mpr hN)),
    trailing_pow ((map_ne_zero_iff _ (splitCoordinate i).injective).mpr hM'), trailing_pow ((map_ne_zero_iff _ (splitCoordinate i).injective).mpr hN)] at H
  dsimp only [A, D] at H
  rw [trailing_split_prod, trailing_split_prod] at H
  have hh := congrArg (fun n : ℕ => n % q) H
  simpa [Nat.add_mod, Nat.mul_mod] using hh

#print axioms fraction_monomial_eq_mod

variable {σ : Type*} {p : ℕ} [Fact p.Prime]

/-- The bounded labels of two rational diagonal normal forms in the paper's
actual residue field agree, independently of their qth power factors. -/
theorem bounded_monomial_unique [Fintype σ] (q : ℕ) (a b : σ → ℕ)
    (ha : ∀ i, a i < q) (hb : ∀ i, b i < q) (U V : (K σ p)ˣ)
    (he : (∏ j, baseReduction σ p (X j : A σ p)^a j) * (U : K σ p)^q =
      (∏ j, baseReduction σ p (X j : A σ p)^b j) * (V : K σ p)^q) :
    a = b := by
  classical
  let e := residueFieldEquiv σ p
  have hh := congrArg e he
  simp only [map_mul,map_pow,map_prod] at hh
  have hx (j : σ) :
      e (baseReduction σ p (X j : A σ p)) =
      algebraMap _ _ (X j : MvPolynomial σ (ZMod p)) := by
    change residueFieldEquiv σ p (baseReduction σ p (X j)) = _
    rw [residueFieldEquiv_baseReduction, MvPolynomial.map_X]
  simp only [hx] at hh
  simp only [← map_pow (algebraMap (MvPolynomial σ (ZMod p)) _),
    ← map_prod (algebraMap (MvPolynomial σ (ZMod p)) _)] at hh
  let U' := Units.map e.toMonoidHom U
  let V' := Units.map e.toMonoidHom V
  have eqmod := fraction_monomial_eq_mod q a b U' V' hh
  funext i
  simpa [Nat.mod_eq_of_lt (ha i), Nat.mod_eq_of_lt (hb i)] using eqmod i

#print axioms bounded_monomial_unique

end ArithmeticJet.LocalizedModel
