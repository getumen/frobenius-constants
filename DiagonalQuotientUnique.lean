import DiagonalQuotient
import DiagonalUniqueness

namespace ArithmeticJet.LocalizedModel
open ArithmeticJet.GroupTower

variable {σ : Type*} {p : ℕ} [Fact p.Prime]

theorem boundedToQ_injective [Fintype σ]
    (k : ℕ) (hk : 0 < k) (m : σ → ℕ) (hm : ∀ i, 0 < m i) (active : σ → Bool) :
    Function.Injective (boundedToQ (p := p) k hk m hm active) := by
  intro a b he
  have he' := QuotientGroup.eq.mp he
  change ∃ z : (K σ p)ˣ, z ^ (p^(k-1)) = (monomialUnit a.val)⁻¹ * monomialUnit b.val at he'
  obtain ⟨z,hz⟩ := he'
  have hz' : monomialUnit a.val * z ^ (p^(k-1)) = monomialUnit b.val := by
    rw [hz, mul_inv_cancel_left]
  have hzv := congrArg (fun u : (K σ p)ˣ => (u : K σ p)) hz'
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, monomialUnit_val] at hzv
  apply Subtype.ext
  apply bounded_monomial_unique (p^(k-1)) a.val b.val a.2.1 b.2.1 z 1
  simpa only [Units.val_one,one_pow,mul_one] using hzv

/-- The solution quotient is in bijection with all allowed bounded monomial labels. -/
noncomputable def diagonalQuotientLabels [Fintype σ]
    (k : ℕ) (hk : 0 < k) (m : σ → ℕ) (hm : ∀ i, 0 < m i) (active : σ → Bool)
    (hclass : ∀ g : (K σ p)ˣ,
       SolvesAt σ p (diagonalLocal m hm active) k (g : K σ p) →
         BoundedDiagonalForm k m active (g : K σ p)) :
    BoundedPowers (p := p) k m active ≃
      Q p (SolvesSubgroup σ p (diagonalLocal m hm active)) (k-1) :=
  Equiv.ofBijective (boundedToQ k hk m hm active)
    ⟨boundedToQ_injective k hk m hm active, boundedToQ_surjective k hk m hm active hclass⟩

#print axioms boundedToQ_injective
#print axioms diagonalQuotientLabels

end ArithmeticJet.LocalizedModel
