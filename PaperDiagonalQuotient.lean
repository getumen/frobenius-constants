import PolynomialDiagonalClassification
import DiagonalQuotientUnique
import DiagonalDigits

namespace ArithmeticJet.LocalizedModel
open ArithmeticJet.GroupTower

variable {σ : Type*} {p : ℕ} [Fact p.Prime]

/-- In diagonal coordinates, each quotient class has exactly one digit tuple. -/
noncomputable def paperDiagonalQuotientDigits [Fintype σ] [DecidableEq σ]
    (order : MonomialOrder σ) (k : ℕ) (hk : 2 ≤ k)
    (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i) (active : σ → Bool) :
    Q p (SolvesSubgroup σ p (diagonalLocal m (fun i => by have := hm i; omega) active)) (k-1) ≃
      (∀ i, Fin (p ^ diagonalFactorLength k m active i)) := by
  let hpos (i : σ) : 0 < m i := by have := hm i; omega
  let hkp : 0 < k := by omega
  exact (diagonalQuotientLabels k hkp m hpos active
    (fun g hg => (rational_diagonal_exact order k hk m hm active (g : K σ p) g.ne_zero).mp hg)).symm.trans
      (boundedDigits k hkp m hpos active)

/-- The exact number of quotient classes for the diagonal family. -/
theorem paper_diagonal_quotient_card [Fintype σ] [DecidableEq σ]
    (order : MonomialOrder σ) (k : ℕ) (hk : 2 ≤ k)
    (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i) (active : σ → Bool) :
    Nat.card (Q p (SolvesSubgroup σ p (diagonalLocal m (fun i => by have := hm i; omega) active)) (k-1)) =
      ∏ i, p ^ diagonalFactorLength k m active i := by
  rw [Nat.card_congr (paperDiagonalQuotientDigits order k hk m hm active),Nat.card_pi]
  simp only [Nat.card_fin]

#print axioms paperDiagonalQuotientDigits
#print axioms paper_diagonal_quotient_card

end ArithmeticJet.LocalizedModel
