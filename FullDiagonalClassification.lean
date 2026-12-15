import PolynomialDiagonalClassification
namespace ArithmeticJet.LocalizedModel
open MvPolynomial ArithmeticJet.Diagonal
variable {σ : Type*} {p : ℕ} [Fact p.Prime]

theorem rational_diagonal_exact_positive [Fintype σ]
    (k : ℕ) (hk : 0 < k) (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i) (active : σ → Bool)
    (g : K σ p) (hg : g ≠ 0) :
    SolvesAt σ p (diagonalLocal m (fun i => by have := hm i; omega) active) k g ↔
      BoundedDiagonalForm k m active g := by
  classical
  by_cases h : 2 ≤ k
  · letI : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
    exact rational_diagonal_exact MonomialOrder.lex k h m hm active g hg
  · have he : k = 1 := by omega
    subst k
    have hpos : ∀ i, 0 < m i := fun i => by have := hm i; omega
    refine (rational_diagonal_of_polynomial (by decide : 0 < 1) m hpos active ?_ g hg).trans
      (diagonal_form_iff_bounded 1 m hpos active g)
    intro a ha _
    refine ⟨0,Units.mk0 _ ha,?_⟩
    simp

#print axioms rational_diagonal_exact_positive
end ArithmeticJet.LocalizedModel
