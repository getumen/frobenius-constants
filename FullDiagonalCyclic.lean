import FullDiagonalClassification
import PaperDiagonalQuotient
import DiagonalCyclic

namespace ArithmeticJet.LocalizedModel
open ArithmeticJet.GroupTower

variable {σ : Type*} {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem cyclicLength_eq (k : ℕ) (m : σ → ℕ) (hm : ∀ i, 0 < m i)
    (active : σ → Bool) (i : σ) :
    diagonalCyclicOrder (p := p) k m active i = p ^ diagonalFactorLength k m active i := by
  change p ^ ((k-1) - diagonalStep k m active i) =
    p ^ diagonalFactorLength k m active i
  congr 1
  unfold diagonalStep diagonalFactorLength
  by_cases ha : active i = true
  · simp only [ha,if_true]
    have := hm i
    omega
  · simp [ha]

/-- The diagonal quotient is the product of the stated cyclic groups.
For inactive coordinates the exponent is k-1, i.e. m_i is infinite. -/
noncomputable def paper_diagonal_cyclic_equiv [Fintype σ]
    (k : ℕ) (hk : 0 < k) (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i) (active : σ → Bool) :
    Q p (SolvesSubgroup σ p (diagonalLocal m (fun i => by have := hm i; omega) active)) (k-1) ≃*
      Multiplicative (∀ i, ZMod (p ^ diagonalFactorLength k m active i)) := by
  let hp' (i : σ) : 0 < m i := by have := hm i; omega
  let e := (diagonalCyclicEquiv (p := p) k m active hk hp' (fun g hg =>
    (rational_diagonal_exact_positive k hk m hm active (g : K σ p) g.ne_zero).mp hg)).symm
  let f := AddEquiv.piCongrRight (fun i =>
    (ZMod.ringEquivCongr (cyclicLength_eq (p := p) k m hp' active i)).toAddEquiv)
  exact e.trans (AddEquiv.toMultiplicative f)

#print axioms paper_diagonal_cyclic_equiv

end ArithmeticJet.LocalizedModel
