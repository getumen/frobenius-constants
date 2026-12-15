import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.Ring

namespace ArithmeticJet.Diagonal
open MvPolynomial

theorem pderiv_expand_std {σ A : Type*} [CommRing A] (p : ℕ) (i : σ)
    (H : MvPolynomial σ A) :
    pderiv i (expand p H) = (p : MvPolynomial σ A) * X i ^ (p - 1) *
      expand p (pderiv i H) := by
  classical
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG => simp only [map_add,hF,hG,mul_add]
  | mul_X F j hF =>
    rw [map_mul, pderiv_mul, hF, expand_X, pderiv_pow, pderiv_mul]
    by_cases hj : j = i
    · subst j
      simp only [pderiv_X_self, mul_one, map_add, map_mul, expand_X]
      ring
    · simp only [pderiv_X_of_ne hj, mul_zero, add_zero, map_mul, expand_X]
      ring

theorem standard_defect_pderiv {σ : Type*} {p : ℕ} [Fact p.Prime]
    (i : σ) (H E : MvPolynomial σ ℤ_[p])
    (hE : expand p H - H ^ p = (p : MvPolynomial σ ℤ_[p]) * E) :
    pderiv i (map PadicInt.toZMod E) =
      X i ^ (p - 1) * (pderiv i (map PadicInt.toZMod H)) ^ p -
        (map PadicInt.toZMod H) ^ (p - 1) * pderiv i (map PadicInt.toZMod H) := by
  have h := congrArg (pderiv i) hE
  have hp : (p : MvPolynomial σ ℤ_[p]) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpC : (p : MvPolynomial σ ℤ_[p]) = C (p : ℤ_[p]) := (map_natCast C p).symm
  rw [map_sub, pderiv_expand_std, pderiv_pow, hpC, pderiv_C_mul] at h
  rw [← hpC] at h
  have hc : pderiv i E =
      X i ^ (p - 1) * expand p (pderiv i H) -
        H ^ (p - 1) * pderiv i H := by
    apply (mul_right_inj' hp).mp
    linear_combination -h
  have hr := congrArg (map PadicInt.toZMod) hc
  simpa only [map_sub,map_mul,map_pow,map_X,map_expand,expand_zmod,← pderiv_map] using hr

#print axioms standard_defect_pderiv

theorem lift_sub_expand_dvd {σ A : Type*} [CommRing A] (p : ℕ)
    (Φ : MvPolynomial σ A →+* MvPolynomial σ A)
    (hC : ∀ r, Φ (C r) = C r)
    (hX : ∀ j, (p : MvPolynomial σ A)^2 ∣ Φ (X j) - X j ^ p)
    (H : MvPolynomial σ A) :
    (p : MvPolynomial σ A)^2 ∣ Φ H - expand p H := by
  induction H using MvPolynomial.induction_on with
  | C r => simp [hC]
  | add F G hF hG =>
    rw [map_add,map_add,show Φ F + Φ G - (expand p F + expand p G) =
      (Φ F - expand p F) + (Φ G - expand p G) by ring]
    exact dvd_add hF hG
  | mul_X F j hF =>
    rw [map_mul,map_mul,expand_X,
      show Φ F * Φ (X j) - expand p F * X j ^ p =
        (Φ F - expand p F) * Φ (X j) + expand p F * (Φ (X j) - X j ^ p) by ring]
    exact dvd_add (hF.mul_right _) ((hX j).mul_left _)

theorem close_defect_pderiv {σ : Type*} {p : ℕ} [Fact p.Prime]
    (Φ : MvPolynomial σ ℤ_[p] →+* MvPolynomial σ ℤ_[p])
    (hC : ∀ r, Φ (C r) = C r)
    (hX : ∀ j, (p : MvPolynomial σ ℤ_[p])^2 ∣ Φ (X j) - X j ^ p)
    (i : σ) (H E : MvPolynomial σ ℤ_[p])
    (hE : Φ H - H ^ p = (p : MvPolynomial σ ℤ_[p]) * E) :
    pderiv i (map PadicInt.toZMod E) =
      X i ^ (p - 1) * (pderiv i (map PadicInt.toZMod H)) ^ p -
        (map PadicInt.toZMod H) ^ (p - 1) * pderiv i (map PadicInt.toZMod H) := by
  obtain ⟨Z,hZ⟩ := lift_sub_expand_dvd p Φ hC hX H
  have hstd : expand p H - H^p =
      (p : MvPolynomial σ ℤ_[p]) * (E - (p : MvPolynomial σ ℤ_[p]) * Z) := by
    linear_combination hE - hZ
  have hp0 : map (PadicInt.toZMod (p:=p)) (p : MvPolynomial σ ℤ_[p]) = 0 := by
    simp
  have hi := standard_defect_pderiv i H _ hstd
  simpa only [map_sub,map_mul,hp0,zero_mul,sub_zero] using hi

#print axioms close_defect_pderiv

end ArithmeticJet.Diagonal
