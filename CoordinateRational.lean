
import DiagonalRealization
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Logic.Equiv.Option

namespace ArithmeticJet.Diagonal
open MvPolynomial

noncomputable def splitCoordinate {σ R : Type*} [CommRing R] [DecidableEq σ] (i : σ) :
    MvPolynomial σ R ≃ₐ[R] Polynomial (MvPolynomial {j : σ // j ≠ i} R) :=
  (renameEquiv R (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft R _)

theorem splitCoordinate_C {σ R : Type*} [CommRing R] [DecidableEq σ]
    (i : σ) (a : R) :
    splitCoordinate i (C a) = Polynomial.C (C a) := by
  simp [splitCoordinate, optionEquivLeft_C]

theorem splitCoordinate_X {σ R : Type*} [CommRing R] [DecidableEq σ]
    (i : σ) :
    splitCoordinate i (X i : MvPolynomial σ R) = Polynomial.X := by
  simp [splitCoordinate, optionEquivLeft_X_none]

theorem splitCoordinate_X_other {σ R : Type*} [CommRing R] [DecidableEq σ]
    (i j : σ) (hj : j ≠ i) :
    splitCoordinate i (X j : MvPolynomial σ R) = Polynomial.C (X ⟨j,hj⟩) := by
  simp [splitCoordinate, optionEquivLeft_X_some, Equiv.optionSubtypeNe_symm_of_ne hj]

theorem splitCoordinate_pderiv {σ R : Type*} [CommRing R] [DecidableEq σ] (i : σ)
    (F : MvPolynomial σ R) :
    splitCoordinate i (pderiv i F) = Polynomial.derivative (splitCoordinate i F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [pderiv_C,map_zero,splitCoordinate_C,Polynomial.derivative_C]
  | add A B hA hB => simp only [map_add,hA,hB]
  | mul_X A j hA =>
    rw [pderiv_mul,map_add,map_mul,map_mul,hA,map_mul,Polynomial.derivative_mul]
    by_cases h : j = i
    · subst j
      rw [pderiv_X_self,map_one,splitCoordinate_X,Polynomial.derivative_X]
    · rw [pderiv_X_of_ne h,map_zero,splitCoordinate_X_other i j h,Polynomial.derivative_C]

/-- Polynomial factorization, and the exact witness of regularity after
clearing denominators in the coordinate-scaled rational logarithmic derivative. -/
theorem rational_log_derivative_factorization
    {K : Type*} [CommRing K] [IsDomain K] (N D : Polynomial K)
    (hN : N ≠ 0) (hD : D ≠ 0) :
    ∃ n m : ℕ, ∃ V W : Polynomial K,
      W.eval 0 ≠ 0 ∧ N*D = Polynomial.X ^ (n+m) * W ∧
      Polynomial.X * (Polynomial.derivative N * D - N * Polynomial.derivative D) =
        Polynomial.X ^ (n+m) * V := by
  obtain ⟨n,A,hNA,hA⟩ := factor_coordinate_power hN
  obtain ⟨m,B,hDB,hB⟩ := factor_coordinate_power hD
  let V := ((n : Polynomial K) - (m : Polynomial K)) * A * B +
    Polynomial.X * (Polynomial.derivative A * B - A * Polynomial.derivative B)
  refine ⟨n,m,V,A*B,?_,?_,?_⟩
  · rw [Polynomial.eval_mul]
    exact mul_ne_zero hA hB
  · rw [hNA,hDB,pow_add]
    ring
  · rw [hNA,hDB]
    exact logarithmic_polynomial_numerator A B n m

/-- A concrete field statement of regularity for a scaled logarithmic derivative. -/
theorem rational_log_derivative_regular
    {K L : Type*} [CommRing K] [IsDomain K] [Field L]
    [Algebra (Polynomial K) L] [IsFractionRing (Polynomial K) L]
    (N D : Polynomial K) (hN : N ≠ 0) (hD : D ≠ 0) :
    let ι := algebraMap (Polynomial K) L
    ∃ V W : Polynomial K, W.eval 0 ≠ 0 ∧
      ι Polynomial.X * ((ι (Polynomial.derivative N) * ι D -
        ι N * ι (Polynomial.derivative D))/(ι N * ι D)) = ι V / ι W := by
  dsimp only
  let ι := algebraMap (Polynomial K) L
  change ∃ V W : Polynomial K, W.eval 0 ≠ 0 ∧
      ι Polynomial.X * ((ι (Polynomial.derivative N) * ι D -
        ι N * ι (Polynomial.derivative D))/(ι N * ι D)) = ι V / ι W
  obtain ⟨n,m,V,W,hW,hden,hnum⟩ := rational_log_derivative_factorization N D hN hD
  refine ⟨V,W,hW,?_⟩
  have hι := IsFractionRing.injective (Polynomial K) L
  have hX : ι Polynomial.X ≠ 0 := fun h => Polynomial.X_ne_zero (hι (h.trans (map_zero ι).symm))
  have ee (P : Polynomial K) (h : P ≠ 0) : ι P ≠ 0 :=
    fun hz => h (hι (hz.trans (map_zero ι).symm))
  have eW : ι W ≠ 0 := ee W (fun h => hW (by simp [h]))
  have hden' := congrArg ι hden
  have hnum' := congrArg ι hnum
  simp only [map_mul,map_pow,map_sub] at hden' hnum'
  rw [← mul_div_assoc,hnum',hden']
  exact mul_div_mul_left _ _ (pow_ne_zero _ hX)

/-- A denominator nonvanishing at the coordinate divisor makes the
cleared rational obstruction evaluate to a nonzero multiple of its scalar. -/
theorem coordinate_obstruction_vanishes_domain {K L : Type*} [CommRing K] [IsDomain K] [Field L]
    [Algebra (Polynomial K) L] [IsFractionRing (Polynomial K) L]
    {p : ℕ} (hp : 1 < p) (A B : Polynomial K) (s : K)
    (hB : B.eval 0 ≠ 0)
    (h : (algebraMap (Polynomial K) L Polynomial.X) ^ (p - 1) *
       ((algebraMap (Polynomial K) L A / algebraMap (Polynomial K) L B) ^ p -
          algebraMap (Polynomial K) L A / algebraMap (Polynomial K) L B) +
       algebraMap (Polynomial K) L (Polynomial.C s) = 0) : s = 0 := by
  let ι := algebraMap (Polynomial K) L
  have hι := IsFractionRing.injective (Polynomial K) L
  have hBn : B ≠ 0 := by
    intro hh
    exact hB (by simp [hh])
  have hBL : ι B ≠ 0 := fun hz => hBn (hι (hz.trans (map_zero ι).symm))
  change ι Polynomial.X ^ (p - 1) * ((ι A / ι B) ^ p - ι A / ι B) +
    ι (Polynomial.C s) = 0 at h
  have hpow : ι B ^ p = ι B ^ (p - 1) * ι B := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hh : ι (Polynomial.X ^ (p - 1) * (A ^ p - A * B ^ (p - 1)) +
    Polynomial.C s * B ^ p) = 0 := by
    simp only [map_add, map_mul, map_sub, map_pow]
    calc
      _ = ι B ^ p * (ι Polynomial.X ^ (p - 1) * ((ι A / ι B) ^ p - ι A / ι B) +
        ι (Polynomial.C s)) := by
          have h1 : ι B ^ p * (ι A / ι B) ^ p = ι A ^ p := by
            rw [← mul_pow, mul_div_cancel₀ _ hBL]
          have h2 : ι B ^ p * (ι A / ι B) = ι A * ι B ^ (p - 1) := by
            rw [hpow, mul_assoc, mul_div_cancel₀ _ hBL, mul_comm]
          calc
            _ = ι Polynomial.X ^ (p - 1) *
                  (ι B ^ p * (ι A / ι B) ^ p - ι B ^ p * (ι A / ι B)) +
                    ι B ^ p * ι (Polynomial.C s) := by rw [h1, h2]; ring
            _ = _ := by ring
      _ = 0 := by rw [h, mul_zero]
  have hz := hι (hh.trans (map_zero ι).symm)
  have he := congrArg (fun P : Polynomial K => P.eval 0) hz
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero,
    zero_pow (show p - 1 ≠ 0 by omega), zero_mul, zero_add,
    mul_eq_zero, pow_ne_zero _ hB, or_false] at he
  exact he


#print axioms coordinate_obstruction_vanishes_domain
#print axioms splitCoordinate_pderiv
#print axioms rational_log_derivative_regular
end ArithmeticJet.Diagonal

