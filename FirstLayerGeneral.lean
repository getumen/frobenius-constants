import FirstLayerTaylor
import DiagonalNumerator

namespace ArithmeticJet.FirstLayer
open MvPolynomial ArithmeticJet.Diagonal

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [Fact p.Prime]

/-- The derivative of the first defect for a general polynomial Frobenius
lift, over the actual p-adic base. This is the unnormalized chain rule. -/
theorem general_defect_derivative
    (B : σ → MvPolynomial σ ℤ_[p]) (j : σ)
    (H D : MvPolynomial σ ℤ_[p])
    (hD : polynomialLift p B H - H^p = (p : MvPolynomial σ ℤ_[p])*D) :
    let ρ := MvPolynomial.map (σ := σ) (PadicInt.toZMod (p := p))
    let h := ρ H
    pderiv j (ρ D) =
      X j^(p-1)*(pderiv j h)^p - h^(p-1)*pderiv j h +
      ∑ i, pderiv j (ρ (B i)) * (pderiv i h)^p := by
  dsimp only
  obtain ⟨Z,hZ⟩ := polynomialLift_first_order p B H
  let P : MvPolynomial σ ℤ_[p] := correctionTerm p B H
  let E := D - P - (p : MvPolynomial σ ℤ_[p])*Z
  have hE : expand p H - H^p = (p : MvPolynomial σ ℤ_[p])*E := by
    dsimp [E,P]
    linear_combination hD - hZ
  have he : D = E + P + (p : MvPolynomial σ ℤ_[p])*Z := by
    dsimp [E]; ring
  have hp0 : MvPolynomial.map (PadicInt.toZMod (p:=p))
      (p : MvPolynomial σ ℤ_[p]) = 0 := by simp
  have hmap : MvPolynomial.map (PadicInt.toZMod (p:=p)) P =
      ∑ i, MvPolynomial.map PadicInt.toZMod (B i) *
        (pderiv i (MvPolynomial.map PadicInt.toZMod H))^p := by
    simp only [P,correctionTerm,map_sum,map_mul,map_expand,expand_zmod,← pderiv_map]
  have hderiv : pderiv j (MvPolynomial.map (PadicInt.toZMod (p:=p)) P) =
      ∑ i, pderiv j (MvPolynomial.map PadicInt.toZMod (B i)) *
        (pderiv i (MvPolynomial.map PadicInt.toZMod H))^p := by
    rw [hmap, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pderiv_mul, pderiv_pow_zmod_zero, mul_zero, add_zero]
  rw [he]
  simp only [map_add,map_mul,hp0,zero_mul,add_zero,
    standard_defect_pderiv j H E hE,hderiv]

#print axioms general_defect_derivative

end ArithmeticJet.FirstLayer
