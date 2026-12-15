import PaperReflection
import DiagonalRealization

namespace ArithmeticJet.LocalizedModel
open MvPolynomial
open ArithmeticJet.Diagonal

variable {σ : Type*} {p : ℕ} [Fact p.Prime]

theorem diagonal_base_reduction (m : σ → ℕ) (hm : ∀ i, 0 < m i)
    (active : σ → Bool) (F : A σ p) :
    baseReduction σ p (diagonalPhi p m active F) = baseReduction σ p F ^ p := by
  have hd := diagonalPhi_base m hm active F
  unfold Approx at hd
  rw [pow_one] at hd
  have hmem : diagonalPhi p m active F - F ^ p ∈ primeIdeal σ p :=
    Ideal.mem_span_singleton.mpr hd
  have hz := (baseReduction_eq_zero σ p _).2 hmem
  simpa only [map_sub, map_pow, sub_eq_zero] using hz

noncomputable abbrev diagonalLocal (m : σ → ℕ) (hm : ∀ i, 0 < m i)
    (active : σ → Bool) : R σ p →+* R σ p :=
  localizedLift σ p (diagonalPhi p m active) (diagonal_base_reduction m hm active)

theorem diagonal_coordinate_nonzero (i : σ) :
    baseReduction σ p (X i : A σ p) ≠ 0 := by
  intro h
  have hm := (baseReduction_eq_zero σ p _).1 h
  have he := congrArg (residuePolynomials σ p) (Ideal.Quotient.eq_zero_iff_mem.2 hm)
  change residuePolynomials σ p (Ideal.Quotient.mk _ (X i : A σ p)) =
    residuePolynomials σ p 0 at he
  rw [map_zero] at he
  have hmap : residuePolynomials σ p (Ideal.Quotient.mk _ (X i : A σ p)) =
      (X i : MvPolynomial σ (ZMod p)) := by
    unfold residuePolynomials
    simp [RingEquiv.trans_apply, RingHom.quotientKerEquivOfSurjective_apply_mk]
  exact X_ne_zero (R := ZMod p) i (hmap.symm.trans he)

/-- The explicit direction of the diagonal normal form, allowing arbitrary rational roots. -/
theorem rational_diagonal_monomial_survives [Fintype σ] {k : ℕ} (hk : 0 < k)
    (m : σ → ℕ) (hm : ∀ i, 0 < m i) (active : σ → Bool)
    (b : σ → ℕ) (h : (K σ p)ˣ) :
    SolvesAt σ p (diagonalLocal m hm active) k
      ((∏ i, baseReduction σ p (X i : A σ p) ^
        (p ^ (if active i then k - m i else 0) * b i)) *
        (h : K σ p) ^ (p ^ (k - 1))) := by
  let x (i : σ) : R σ p := algebraMap (A σ p) (R σ p) (X i)
  let ℓ (i : σ) := if active i then m i else k
  let t (i : σ) := if active i then k - m i else 0
  let Φ : R σ p →+* R σ p := diagonalLocal m hm active
  obtain ⟨H, hH⟩ := reduction_surjective σ p (h : K σ p)
  have hx : ∀ i, Approx p (ℓ i) Φ (x i) := by
    intro i
    unfold Approx
    have hmap : Φ (x i) = algebraMap (A σ p) (R σ p) (diagonalPhi p m active (X i)) :=
      Localization.localRingHom_to_map _ _ _ _ _
    rw [hmap, ← map_pow, ← map_sub, diagonalPhi_X, add_sub_cancel_left]
    split <;> rename_i ha
    · refine ⟨x i, ?_⟩
      simp [ℓ, ha, x]
    · simp
  have hbase : Approx p 1 Φ H := by
    unfold Approx
    rw [pow_one, ← reduction_eq_zero, map_sub, map_pow,
      localizedLift_residue σ p (diagonalPhi p m active) (diagonal_base_reduction m hm active)]
    exact sub_self _
  have hm' : ∀ i, 0 < ℓ i := by
    intro i
    dsimp [ℓ]
    split
    · exact hm i
    · exact hk
  have ht : ∀ i, k ≤ ℓ i + t i := by
    intro i
    dsimp [ℓ, t]
    split
    · omega
    · simp
  let F := (∏ i, x i ^ (p ^ t i * b i)) * H ^ (p ^ (k - 1))
  have hF : reduction σ p F =
      ((∏ i, baseReduction σ p (X i : A σ p) ^ (p ^ t i * b i)) *
        (h : K σ p) ^ (p ^ (k - 1))) := by
    simp only [F, map_mul, map_prod, map_pow, hH]
    rfl
  have hu : IsUnit F := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit F).mp
    rw [show IsLocalRing.residue (R σ p) F = reduction σ p F by rfl, hF]
    exact mul_ne_zero
      (Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (diagonal_coordinate_nonzero i)))
      (pow_ne_zero _ h.ne_zero)
  exact ⟨F, hu, hF, diagonal_explicit (Fact.out : p.Prime) hk Φ x ℓ t b H hm' ht hx hbase⟩

#print axioms rational_diagonal_monomial_survives

end ArithmeticJet.LocalizedModel
