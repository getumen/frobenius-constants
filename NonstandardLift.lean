
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.Tactic.Ring

namespace ArithmeticJet.Nonstandard

/-- The first-step obstruction, for an arbitrary Frobenius lift Phi. -/
theorem correction_iff {R : Type*} [CommRing R] [IsDomain R] {p : ℕ}
    (hp : p.Prime) (hpn : (p : R) ≠ 0) (Phi : R →+* R) (U G D : R)
    (hD : Phi U - U ^ p = (p : R) * D) :
    (p : R) ^ 2 ∣ Phi (U + (p : R) * G) - (U + (p : R) * G) ^ p ↔
      (p : R) ∣ D + Phi G := by
  have hg : (p : R) ^ 2 ∣ ((p : R) * G + U) ^ p - U ^ p := by
    apply Nat.Prime.dvd_add_pow_sub_pow_of_dvd _ _ hp
    · rw [mul_pow]
      exact (pow_dvd_pow _ hp.two_le).mul_right _
    · exact ⟨G, by ring⟩
  rw [add_comm ((p : R) * G) U] at hg
  have hpart : Phi (U + (p : R) * G) - (U + (p : R) * G) ^ p =
      (p : R) * (D + Phi G) - ((U + (p : R) * G) ^ p - U ^ p) := by
    rw [map_add, map_mul, map_natCast]
    have hd : Phi U = (p : R) * D + U ^ p := by rw [← hD]; ring
    rw [hd]
    ring
  rw [hpart, dvd_sub_left hg, pow_two, mul_dvd_mul_iff_left hpn]

open MvPolynomial

noncomputable def phi2 : MvPolynomial Unit ℤ →+* MvPolynomial Unit ℤ :=
  eval₂Hom C (fun i => X i ^ 2 + 2 * X i)

theorem phi2_X (i : Unit) : phi2 (X i) = X i ^ 2 + 2 * X i := by
  simp [phi2]

theorem phi2_red (G : MvPolynomial Unit ℤ) :
    map (Int.castRingHom (ZMod 2)) (phi2 G) =
      expand 2 (map (Int.castRingHom (ZMod 2)) G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [phi2]
  | add A B hA hB => simp only [map_add, hA, hB]
  | mul_X A i hA =>
    simp only [map_mul, hA, phi2_X, map_add, map_pow, map_ofNat, map_X, expand_X]
    have h : (2 : MvPolynomial Unit (ZMod 2)) = 0 := by
      rw [← map_ofNat C]
      rw [show (2 : ZMod 2) = 0 by decide, map_zero]
    rw [h, zero_mul, add_zero]

private theorem coeff_off_expand {A : Type*} [CommSemiring A] (G : MvPolynomial Unit A) :
    coeff (Finsupp.single () 1) (expand 2 G) = 0 := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial r a =>
    rw [expand_monomial]
    have hpow : (∏ i ∈ r.support, ((X i : MvPolynomial Unit A) ^ 2) ^ r i) =
        (∏ i ∈ r.support, (X i : MvPolynomial Unit A) ^ r i) ^ 2 := by
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 (r i)]
    rw [hpow, prod_X_pow_eq_monomial, monomial_pow, one_pow, C_mul_monomial, mul_one,
      coeff_monomial]
    have hre : ¬ (2 : ℕ) • r = Finsupp.single () 1 := by
      intro hr
      have hh := congrArg (fun d : Unit →₀ ℕ => d ()) hr
      simp only [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.single_eq_same] at hh
      omega
    rw [if_neg hre]
  | add A B hA hB => simp only [map_add, coeff_add, hA, hB, add_zero]

/-- For the lift X ↦ X² + 2X, the residue X has no invariant lift mod 4. -/
theorem phi2_no_lift (F : MvPolynomial Unit ℤ)
    (hred : (2 : MvPolynomial Unit ℤ) ∣ F - X ()) :
    ¬ (2 : MvPolynomial Unit ℤ) ^ 2 ∣ phi2 F - F ^ 2 := by
  obtain ⟨G,hG⟩ := hred
  have hF : F = X () + 2 * G := by
    rw [← hG]
    ring
  intro hd
  rw [hF] at hd
  have h := (correction_iff Nat.prime_two (by norm_num) phi2 (X ()) G (X ())
    (by rw [phi2_X]; ring)).mp hd
  rw [← map_natCast (C : ℤ →+* MvPolynomial Unit ℤ) 2, C_dvd_iff_zmod,
    map_add, map_X, phi2_red] at h
  have hh := congrArg (coeff (Finsupp.single () 1)) h
  simp only [coeff_add, coeff_off_expand, X, coeff_monomial, if_true, add_zero, coeff_zero,
    one_ne_zero] at hh

#print axioms correction_iff
#print axioms phi2_no_lift

end ArithmeticJet.Nonstandard

