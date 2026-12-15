
import DiagonalRealization

namespace ArithmeticJet.Diagonal

open MvPolynomial

theorem pderiv_expand {σ R : Type*} [CommRing R] (p : ℕ) (i : σ)
    (F : MvPolynomial σ R) :
    pderiv i (expand p F) = 
      (p : MvPolynomial σ R) * X i ^ (p-1) * expand p (pderiv i F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add A B hA hB => simp only [map_add,hA,hB,mul_add]
  | mul_X A j hA =>
    rw [map_mul,expand_X,pderiv_mul,hA,pderiv_mul,pderiv_pow,map_add,map_mul]
    by_cases hij : j = i
    · subst j
      simp only [pderiv_X_self,mul_one,expand_X]
      ring
    · simp only [pderiv_X_of_ne hij,map_zero,mul_zero,add_zero,expand_X,mul_assoc]

theorem diagonal_approx_standard {σ : Type*} {p : ℕ} [Fact p.Prime]
    (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i) (active : σ → Bool)
    (F : MvPolynomial σ ℤ_[p]) :
    (p : MvPolynomial σ ℤ_[p]) ^ 2 ∣ diagonalPhi p m active F - expand p F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [diagonalPhi]
  | add A B hA hB =>
    rw [map_add,map_add]
    exact (show (p : MvPolynomial σ ℤ_[p]) ^ 2 ∣
      (diagonalPhi p m active A - expand p A) +
        (diagonalPhi p m active B - expand p B) from dvd_add hA hB).trans
          (by rw [show diagonalPhi p m active A + diagonalPhi p m active B -
              (expand p A + expand p B) =
                (diagonalPhi p m active A - expand p A) +
                  (diagonalPhi p m active B - expand p B) by ring])
  | mul_X A i hA =>
    have hx : (p : MvPolynomial σ ℤ_[p]) ^ 2 ∣
        diagonalPhi p m active (X i : MvPolynomial σ ℤ_[p]) - expand p (X i) :=
      (pow_dvd_pow _ (hm i)).trans (by
        rw [diagonalPhi_X,expand_X]
        split <;> simp)
    rw [map_mul,map_mul]
    have hh := dvd_add (hA.mul_right (diagonalPhi p m active (X i)))
      (hx.mul_left (expand p A))
    convert hh using 1
    ring

theorem derivative_of_standard_defect {σ : Type*} {p : ℕ} [Fact p.Prime]
    (i : σ) (H D : MvPolynomial σ ℤ_[p])
    (hD : expand p H - H ^ p = (p : MvPolynomial σ ℤ_[p])*D) :
    pderiv i (map PadicInt.toZMod D) =
      X i^(p-1)*pderiv i (map PadicInt.toZMod H)^p -
      map PadicInt.toZMod H^(p-1)*pderiv i (map PadicInt.toZMod H) := by
  have h := congrArg (pderiv i : MvPolynomial σ ℤ_[p] → MvPolynomial σ ℤ_[p]) hD
  rw [map_sub,pderiv_expand,pderiv_pow,← map_natCast C p,pderiv_C_mul,map_natCast] at h
  rw [mul_assoc,mul_assoc,← mul_sub] at h
  have hp0 : (p : MvPolynomial σ ℤ_[p]) ≠ 0 := by
    rw [← map_natCast C p]
    exact C_ne_zero.mpr PadicInt.prime_p.ne_zero
  have he := mul_left_cancel₀ hp0 h
  have hr := congrArg (map PadicInt.toZMod) he
  simp only [map_sub,map_mul,map_pow,map_X,map_expand,expand_zmod,← pderiv_map] at hr
  exact hr.symm

theorem derivative_of_diagonal_defect {σ : Type*} {p : ℕ} [Fact p.Prime]
    (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i) (active : σ → Bool)
    (i : σ) (H D : MvPolynomial σ ℤ_[p])
    (hD : diagonalPhi p m active H - H^p = (p : MvPolynomial σ ℤ_[p])*D) :
    pderiv i (map PadicInt.toZMod D) =
      X i^(p-1)*pderiv i (map PadicInt.toZMod H)^p -
      map PadicInt.toZMod H^(p-1)*pderiv i (map PadicInt.toZMod H) := by
  obtain ⟨D₀,hD₀⟩ := padic_base (p := p) H
  have h : (p : MvPolynomial σ ℤ_[p]) ^ 2 ∣
      (p : MvPolynomial σ ℤ_[p])*(D-D₀) := by
    rw [mul_sub,← hD,← hD₀,sub_sub_sub_cancel_right]
    exact diagonal_approx_standard m hm active H
  have hp0 : (p : MvPolynomial σ ℤ_[p]) ≠ 0 := by
    rw [← map_natCast C p]
    exact C_ne_zero.mpr PadicInt.prime_p.ne_zero
  rw [pow_two,mul_dvd_mul_iff_left hp0] at h
  have hker : ∀ x : ℤ_[p], PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
    intro x
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
  rw [← map_natCast C p,C_dvd_iff_map_hom_eq_zero PadicInt.toZMod _ hker,
    map_sub,sub_eq_zero] at h
  rw [h]
  exact derivative_of_standard_defect i H D₀ hD₀

#print axioms derivative_of_diagonal_defect

end ArithmeticJet.Diagonal

