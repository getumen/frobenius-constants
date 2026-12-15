import PaperDiagonal
import CandidateObstruction

namespace ArithmeticJet.LocalizedModel
open MvPolynomial ArithmeticJet.Diagonal

variable {σ : Type*} {p : ℕ} [Fact p.Prime]

theorem map_unit_inv_pow {T L : Type*} [CommRing T] [Field L] (f : T →+* L) (u : Tˣ) (n : ℕ) :
    f ((((u^n)⁻¹ : Tˣ) : T)) = (f (u : T)^n)⁻¹ := by
  change (((Units.map f.toMonoidHom ((u^n)⁻¹) : Lˣ)) : L) = _
  rw [map_inv, Units.val_inv_eq_inv_val, map_pow, Units.val_pow_eq_pow_val]
  rfl

/-- Exact correction criterion for a diagonal monomial normal-form candidate
in the localized polynomial ring. Here inactive coordinates represent m_i=∞. -/
theorem paper_diagonal_obstruction [Fintype σ]
    (k : ℕ) (hk : 2 ≤ k) (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i)
    (active : σ → Bool) (b : σ → ℕ)
    (H : (R σ p)ˣ) (D : R σ p)
    (hD : diagonalLocal m (fun i => by have := hm i; omega) active (H : R σ p) -
      (H : R σ p)^p = (p : R σ p) * D) :
    let t (i : σ) := if active i then k - m i else 0
    let h := reduction σ p (H : R σ p)
    let W := reduction σ p D / h^p
    let Xbar (i : σ) := baseReduction σ p (X i : A σ p)
    let f := (∏ i, Xbar i ^ (p ^ t i * b i)) * h ^ (p ^ (k-1))
    SolvesAt σ p (diagonalLocal m (fun i => by have := hm i; omega) active) (k+1) f ↔
      ∃ z : K σ p, z^p =
        (∑ i, if active i = true ∧ m i + t i = k
          then (b i : K σ p) * (Xbar i / Xbar i ^ p) else 0) +
          W + (if p = 2 then W^2 else 0) := by
  classical
  dsimp only
  let hmpos (i : σ) : 0 < m i := by have := hm i; omega
  let x (i : σ) : R σ p := algebraMap (A σ p) (R σ p) (X i)
  let Φ : R σ p →+* R σ p := diagonalLocal m hmpos active
  let t (i : σ) := if active i then k - m i else 0
  let ℓ (i : σ) := if active i then m i else k
  let u (i : σ) : (R σ p)ˣ :=
    IsUnit.unit ((IsLocalRing.residue_ne_zero_iff_isUnit (x i)).mp
      (diagonal_coordinate_nonzero (p := p) i))
  have hu (i : σ) : (u i : R σ p) = x i := IsUnit.unit_spec _
  let E (i : σ) : R σ p := if active i then x i * (((u i ^ p)⁻¹ : (R σ p)ˣ) : R σ p) else 0
  let W : R σ p := D * (((H ^ p)⁻¹ : (R σ p)ˣ) : R σ p)
  let F : R σ p := (∏ i, x i ^ (p ^ t i * b i)) * (H : R σ p) ^ (p ^ (k-1))
  have hred : reduction σ p F =
      (∏ i, baseReduction σ p (X i : A σ p) ^ (p ^ t i * b i)) *
        (reduction σ p (H : R σ p)) ^ (p ^ (k-1)) := by simp [F, x]
  have hpart : reduction σ p (H : R σ p) ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit (H : R σ p)).2 H.isUnit
  have hF : reduction σ p F ≠ 0 := by
    rw [hred]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 (fun i _ =>
      pow_ne_zero _ (diagonal_coordinate_nonzero (p := p) i))) (pow_ne_zero _ hpart)
  have hx (i : σ) : Φ (x i) = x i ^ p * (1 + (p : R σ p) ^ (ℓ i) * E i) := by
    have hmap : Φ (x i) = algebraMap (A σ p) (R σ p) (diagonalPhi p m active (X i)) :=
      Localization.localRingHom_to_map _ _ _ _ _
    rw [hmap,diagonalPhi_X,map_add,map_pow]
    by_cases hact : active i = true
    · simp only [hact, if_true, map_mul, map_pow, map_natCast, ℓ, E, ← show
        algebraMap (A σ p) (R σ p) (X i) = x i by rfl]
      change x i ^ p + (p : R σ p) ^ m i * x i = _
      rw [← hu i]
      exact normalize_unit_factor _ _ _
    · simp [hact, ℓ, E, x]
  have hHN : Φ (H : R σ p) = (H : R σ p)^p * (1+(p : R σ p)*W) := by
    calc
      _ = (H : R σ p)^p + (p : R σ p)*D := sub_eq_iff_eq_add'.mp hD
      _ = _ := normalize_unit_factor H _ D
  have hm' (i : σ) : 2 ≤ ℓ i := by
    dsimp [ℓ]
    split
    · exact hm i
    · exact hk
  have ht (i : σ) : k ≤ ℓ i + t i := by
    dsimp [ℓ,t]
    split
    · omega
    · simp
  have hc := candidate_obstruction (Fact.out : p.Prime) (prime_ne_zero σ p)
    (reduction σ p) Φ (reduction_surjective σ p) (reduction_eq_zero σ p)
    (localizedLift_residue σ p _ _) k hk ℓ t b hm' ht x E H W hx hHN F rfl hF
  have hW : reduction σ p W =
      reduction σ p D / (reduction σ p (H : R σ p)) ^ p := by
    rw [show W = D * (((H ^ p)⁻¹ : (R σ p)ˣ) : R σ p) by rfl,map_mul,map_unit_inv_pow,div_eq_mul_inv]
  have hE : ∀ i, (if ℓ i + t i = k then (b i : K σ p) * reduction σ p (E i) else 0) =
      (if active i = true ∧ m i + t i = k then (b i : K σ p) *
        (baseReduction σ p (X i : A σ p) / baseReduction σ p (X i : A σ p)^p) else 0) := by
    intro i
    by_cases hact : active i = true
    · simp only [ℓ, E, hact, if_true, true_and,map_mul,map_unit_inv_pow,hu,div_eq_mul_inv]
      rfl
    · simp [hact, ℓ, t, E]
  rw [← hred, solvesAt_iff σ p Φ _ _ hF, hc, hW]
  simp_rw [hE]
  rfl

#print axioms paper_diagonal_obstruction

end ArithmeticJet.LocalizedModel
