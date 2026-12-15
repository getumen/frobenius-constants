import RationalDiagonal

namespace ArithmeticJet.LocalizedModel
open MvPolynomial ArithmeticJet.Diagonal

variable {σ : Type*} {p : ℕ} [Fact p.Prime]

/-- The bounded exponent form in the manuscript's classification of S_k. -/
def BoundedDiagonalForm [Fintype σ] (k : ℕ) (m : σ → ℕ) (active : σ → Bool)
    (g : K σ p) : Prop :=
  ∃ a : σ → ℕ, (∀ i, a i < p ^ (k - 1)) ∧
    (∀ i, p ^ (if active i then k - m i else 0) ∣ a i) ∧
    ∃ h : (K σ p)ˣ,
      g = (∏ i, baseReduction σ p (X i : A σ p) ^ (a i)) *
        (h : K σ p) ^ (p ^ (k - 1))

theorem diagonal_form_iff_bounded [Fintype σ] (k : ℕ)
    (m : σ → ℕ) (hm : ∀ i, 0 < m i) (active : σ → Bool) (g : K σ p) :
    DiagonalForm k m active g ↔ BoundedDiagonalForm k m active g := by
  classical
  let t (i : σ) := if active i then k - m i else 0
  let q := p ^ (k - 1)
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  let x (i : σ) := baseReduction σ p (X i : A σ p)
  constructor
  · rintro ⟨b,h,he⟩
    let a (i : σ) := p ^ (t i) * b i
    let r (i : σ) := a i % q
    let j (i : σ) := a i / q
    have hrt (i : σ) : p ^ t i ∣ r i := by
      have hle : t i ≤ k - 1 := by
        dsimp [t]
        split
        · have := hm i; omega
        · omega
      exact (Nat.dvd_mod_iff (pow_dvd_pow p hle)).2 (by simp [a])
    let M : (K σ p)ˣ := ∏ i, Units.mk0 (x i) (diagonal_coordinate_nonzero (p := p) i) ^ (j i)
    refine ⟨r,fun i => Nat.mod_lt _ hq,hrt,M*h,?_⟩
    change g = (∏ i, x i ^ r i) * ((M*h : (K σ p)ˣ) : K σ p)^q
    change g = (∏ i, x i ^ a i) * (h : K σ p)^q at he
    rw [he,Units.val_mul,mul_pow]
    have hM : (M : K σ p) = ∏ i, x i ^ j i := by
      simp [M]
    rw [hM,← Finset.prod_pow,← mul_assoc,← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul,← pow_add, Nat.mul_comm (j i), Nat.mod_add_div]
  · rintro ⟨a,_,ha,h,hg⟩
    choose b hb using ha
    refine ⟨b,h,?_⟩
    simpa only [← hb] using hg

#print axioms diagonal_form_iff_bounded

end ArithmeticJet.LocalizedModel
