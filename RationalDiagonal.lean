import PaperDiagonal
import PaperTower
import RationalReduction

namespace ArithmeticJet.LocalizedModel
open MvPolynomial ArithmeticJet.Diagonal

variable {σ : Type*} {p : ℕ} [Fact p.Prime]

/-- A diagonal normal form with unrestricted multiples of the prescribed powers. -/
def DiagonalForm [Fintype σ] (k : ℕ) (m : σ → ℕ) (active : σ → Bool)
    (g : K σ p) : Prop :=
  ∃ b : σ → ℕ, ∃ h : (K σ p)ˣ,
    g = (∏ i, baseReduction σ p (X i : A σ p) ^
      (p ^ (if active i then k - m i else 0) * b i)) *
      (h : K σ p) ^ (p ^ (k - 1))

theorem rational_diagonal_of_polynomial [Fintype σ] {k : ℕ} (hk : 0 < k)
    (m : σ → ℕ) (hm : ∀ i, 0 < m i) (active : σ → Bool)
    (hpoly : ∀ a : A σ p, baseReduction σ p a ≠ 0 →
      SolvesAt σ p (diagonalLocal m hm active) k (baseReduction σ p a) →
      DiagonalForm k m active (baseReduction σ p a))
    (g : K σ p) (hg : g ≠ 0) :
    SolvesAt σ p (diagonalLocal m hm active) k g ↔ DiagonalForm k m active g := by
  let Φ : R σ p →+* R σ p := diagonalLocal m hm active
  let q := p ^ (k - 1)
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  constructor
  · intro h
    obtain ⟨a, b, ha, hb, hab⟩ := clear_denominator g hg q hq
    let U := Units.mk0 (baseReduction σ p b) hb
    let G := Units.mk0 g hg
    have hbq : SolvesAt σ p Φ k ((U : K σ p)^q) := by
      simpa only [Pi.zero_apply,mul_zero,pow_zero,Finset.prod_const_one,one_mul] using
        rational_diagonal_monomial_survives hk m hm active (0 : σ → ℕ) U
    have he : k - 1 + 1 = k := by omega
    have hGm : G ∈ SolvesSubgroup σ p Φ (k-1) := by
      rw [solvesSubgroup_iff,he]
      exact h
    have hUm : U^q ∈ SolvesSubgroup σ p Φ (k-1) := by
      rw [solvesSubgroup_iff,he,Units.val_pow_eq_pow_val]
      exact hbq
    have haS : SolvesAt σ p Φ k (baseReduction σ p a) := by
      have hmS := (SolvesSubgroup σ p Φ (k-1)).mul_mem hGm hUm
      rw [solvesSubgroup_iff, he, Units.val_mul, Units.val_pow_eq_pow_val] at hmS
      change g * (baseReduction σ p b)^q = baseReduction σ p a at hab
      change SolvesAt σ p Φ k (g * (baseReduction σ p b)^q) at hmS
      rwa [← hab]
    obtain ⟨s, h₀, hs⟩ := hpoly a ha haS
    refine ⟨s,h₀ * U⁻¹,?_⟩
    change g = (∏ i, _) * ((h₀ * U⁻¹ : (K σ p)ˣ) : K σ p)^q
    have hab' : g * (U : K σ p)^q = baseReduction σ p a := hab
    have hbqne : (U : K σ p)^q ≠ 0 := pow_ne_zero _ U.ne_zero
    rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_pow, inv_pow, ← mul_assoc,
      ← hs, ← hab', mul_inv_cancel_right₀ hbqne]
  · rintro ⟨b,h,rfl⟩
    exact rational_diagonal_monomial_survives hk m hm active b h

#print axioms rational_diagonal_of_polynomial

end ArithmeticJet.LocalizedModel
