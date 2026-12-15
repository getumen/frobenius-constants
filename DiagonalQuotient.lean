import DiagonalResidues

namespace ArithmeticJet.LocalizedModel
open MvPolynomial ArithmeticJet.GroupTower

variable {σ : Type*} {p : ℕ} [Fact p.Prime]

abbrev BoundedPowers (k : ℕ) (m : σ → ℕ) (active : σ → Bool) :=
  {a : σ → ℕ // (∀ i, a i < p ^ (k-1)) ∧
    (∀ i, p ^ (if active i then k - m i else 0) ∣ a i)}

noncomputable def residueCoordinate (i : σ) : (K σ p)ˣ :=
  Units.mk0 (baseReduction σ p (X i : A σ p)) (diagonal_coordinate_nonzero i)

theorem residueCoordinate_val (i : σ) :
    ((residueCoordinate (p := p) i) : K σ p) = baseReduction σ p (X i : A σ p) := rfl

noncomputable def monomialUnit [Fintype σ] (a : σ → ℕ) : (K σ p)ˣ :=
  ∏ i, residueCoordinate i ^ a i

theorem monomialUnit_val [Fintype σ] (a : σ → ℕ) :
    ((monomialUnit a : (K σ p)ˣ) : K σ p) =
      ∏ i, baseReduction σ p (X i : A σ p) ^ a i := by
  simp [monomialUnit, residueCoordinate_val]

theorem monomialUnit_survives [Fintype σ]
    (k : ℕ) (hk : 0 < k) (m : σ → ℕ) (hm : ∀ i, 0 < m i) (active : σ → Bool)
    (a : BoundedPowers (p := p) k m active) :
    monomialUnit a.val ∈ SolvesSubgroup σ p (diagonalLocal m hm active) (k-1) := by
  rw [solvesSubgroup_iff, monomialUnit_val, show k-1+1=k by omega]
  choose b hb using a.2.2
  have hh := rational_diagonal_monomial_survives hk m hm active b (1 : (K σ p)ˣ)
  simpa only [Units.val_one,one_pow,mul_one,← hb] using hh

/-- Map each bounded allowed exponent tuple to its solution class. -/
noncomputable def boundedToQ [Fintype σ]
    (k : ℕ) (hk : 0 < k) (m : σ → ℕ) (hm : ∀ i, 0 < m i) (active : σ → Bool) :
    BoundedPowers (p := p) k m active →
      Q p (SolvesSubgroup σ p (diagonalLocal m hm active)) (k-1) :=
  fun a => QuotientGroup.mk ⟨monomialUnit a.val, monomialUnit_survives k hk m hm active a⟩

theorem boundedToQ_surjective [Fintype σ]
    (k : ℕ) (hk : 0 < k) (m : σ → ℕ) (hm : ∀ i, 0 < m i) (active : σ → Bool)
    (hclass : ∀ g : (K σ p)ˣ,
       SolvesAt σ p (diagonalLocal m hm active) k (g : K σ p) →
         BoundedDiagonalForm k m active (g : K σ p)) :
    Function.Surjective (boundedToQ (p := p) k hk m hm active) := by
  intro y
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
  have hsol := (solvesSubgroup_iff σ p _ (k-1) g.val).1 g.2
  rw [show k-1+1=k by omega] at hsol
  obtain ⟨a,ha,hd,h,he⟩ := hclass g.val hsol
  let av : BoundedPowers (p := p) k m active := ⟨a,ha,hd⟩
  refine ⟨av,?_⟩
  change QuotientGroup.mk (⟨monomialUnit a, monomialUnit_survives k hk m hm active av⟩ :
    SolvesSubgroup σ p (diagonalLocal m hm active) (k-1)) = QuotientGroup.mk g
  apply QuotientGroup.eq.mpr
  change ∃ z : (K σ p)ˣ, z ^ (p^(k-1)) = (monomialUnit a)⁻¹ * g.val
  refine ⟨h,?_⟩
  have hg : g.val = (monomialUnit a) * h ^ (p^(k-1)) := by
    apply Units.ext
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, monomialUnit_val] using he
  rw [hg, inv_mul_cancel_left]

#print axioms boundedToQ_surjective

end ArithmeticJet.LocalizedModel
