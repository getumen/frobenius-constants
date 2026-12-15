import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing

namespace ArithmeticJet.Determinant
open scoped Matrix
variable {σ A : Type*} [Fintype σ] [DecidableEq σ] [CommRing A] [IsDomain A]

/-- A primitive pole in a fixed vector forces its prime into the determinant. -/
theorem prime_dvd_det_of_cleared_pole (M : Matrix σ σ A) (P D : A) (W : σ → A)
    (hP : Prime P) (n : ℕ) (hn : 1 < n) (i : σ) (hi : ¬ P ∣ W i)
    (h : ∀ j, (P*D)^(n-1) * W j = ∑ l, M j l * (W l)^n) : P ∣ M.det := by
  let I : Ideal A := Ideal.span {P}
  letI : I.IsPrime := (Ideal.span_singleton_prime hP.ne_zero).2 hP
  let q := Ideal.Quotient.mk I
  have hq : q P = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self P)
  let V : σ → A ⧸ I := fun j => (q (W j))^n
  have hV : (M.map q) *ᵥ V = 0 := by
    ext j
    have hj := congrArg q (h j)
    simp only [map_mul,map_pow,map_sum] at hj
    simp only [hq,zero_mul,zero_pow (by omega : n-1 ≠ 0),Matrix.mulVec,dotProduct,
      Matrix.map_apply,Pi.zero_apply,V] at hj ⊢
    exact hj.symm
  by_contra hh
  have hd : (M.map q).det ≠ 0 := by
    change (q.mapMatrix M).det ≠ 0
    rw [← RingHom.map_det]
    intro hz
    exact hh (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hz))
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hd hV
  have hqW : q (W i) ≠ 0 := fun hz => hi (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hz))
  exact pow_ne_zero n hqW (congrFun hz i)

theorem prime_dvd_det_of_fraction_pole (M : Matrix σ σ A) (P D : A) (W : σ → A)
    (hP : Prime P) (hD : D ≠ 0) (n : ℕ) (hn : 1 < n) (i : σ) (hi : ¬ P ∣ W i)
    (h : let ι := algebraMap A (FractionRing A); let u := fun j => ι (W j) / ι (P*D);
      ∀ j, u j = ∑ l, ι (M j l) * (u l)^n) : P ∣ M.det := by
  let ι := algebraMap A (FractionRing A)
  let U := ι (P*D)
  have hU : U ≠ 0 := fun hz => mul_ne_zero hP.ne_zero hD
    ((IsFractionRing.injective A (FractionRing A)) (hz.trans (map_zero ι).symm))
  apply prime_dvd_det_of_cleared_pole M P D W hP n hn i hi
  intro j
  apply IsFractionRing.injective A (FractionRing A)
  simp only [map_mul,map_pow,map_sum]
  rw [← map_mul]
  change U^(n-1)*ι (W j) = ∑ l, ι (M j l) * (ι (W l))^n
  have hj : ι (W j) / U = ∑ l, ι (M j l) * (ι (W l) / U)^n := h j
  simp_rw [div_pow, ← mul_div_assoc] at hj
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul] at hj
  simp_rw [← div_eq_mul_inv] at hj
  have hj' := (eq_div_iff (pow_ne_zero n hU)).1 hj
  rw [← hj', div_mul_eq_mul_div, mul_comm (ι (W j)), ← div_mul_eq_mul_div]
  congr 1
  apply (eq_div_iff hU).2
  rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ n by omega)]

#print axioms prime_dvd_det_of_fraction_pole
end ArithmeticJet.Determinant
