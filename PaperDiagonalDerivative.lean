import PaperObstruction
import RationalReduction
import DiagonalNumerator

namespace ArithmeticJet.LocalizedModel
open MvPolynomial ArithmeticJet.Diagonal

variable {σ : Type*} {p : ℕ} [Fact p.Prime]

/-- Transfer the normalized localized obstruction to the denominator-cleared
differential identity over the polynomial residue ring. -/
theorem polynomial_candidate_derivative [Fintype σ] [DecidableEq σ]
    (k : ℕ) (hk : 2 ≤ k) (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i)
    (active : σ → Bool) (b : σ → ℕ)
    (H D : A σ p) (hH : baseReduction σ p H ≠ 0)
    (hD : diagonalPhi p m active H - H^p = (p : A σ p) * D)
    (hs : let t (i : σ) := if active i then k - m i else 0
          let f := (∏ i, baseReduction σ p (X i : A σ p)^(p^t i*b i)) *
            (baseReduction σ p H)^(p^(k-1))
          SolvesAt σ p (diagonalLocal m (fun i => by have := hm i; omega) active) (k+1) f)
    (i : σ) :
    let t (j : σ) := if active j then k - m j else 0
    let c (j : σ) : ZMod p := if active j = true ∧ m j + t j = k then (b j : ZMod p) else 0
    let h := map PadicInt.toZMod H
    C (c i) * h^p + (X i)^p * pderiv i (map PadicInt.toZMod D) = 0 := by
  classical
  dsimp only at hs ⊢
  let a : A σ p →+* R σ p := algebraMap _ _
  let Hu : (R σ p)ˣ := IsUnit.unit ((IsLocalRing.residue_ne_zero_iff_isUnit (a H)).mp hH)
  have hu : (Hu : R σ p) = a H := IsUnit.unit_spec _
  have hmap : diagonalLocal m (fun i => by have := hm i; omega) active (Hu : R σ p) -
      (Hu : R σ p)^p = (p : R σ p) * a D := by
    rw [hu]
    change diagonalLocal m (fun i => by have := hm i; omega) active
      (algebraMap (A σ p) (R σ p) H) - (a H)^p = _
    have hl : diagonalLocal m (fun i => by have := hm i; omega) active (a H) =
        a (diagonalPhi p m active H) := Localization.localRingHom_to_map _ _ _ _ _
    rw [← show a H = algebraMap (A σ p) (R σ p) H by rfl, hl]
    simpa only [map_sub,map_pow,map_mul,map_natCast] using congrArg a hD
  have he := paper_diagonal_obstruction k hk m hm active b Hu (a D) hmap
  dsimp only at he
  rw [hu] at he
  have hr (S : A σ p) : reduction σ p (a S) = baseReduction σ p S := rfl
  rw [hr,hr] at he
  obtain ⟨v,hv⟩ := he.mp hs
  let ρ := residueFieldEquiv σ p
  let t (j : σ) := if active j then k - m j else 0
  let c (j : σ) : ZMod p := if active j = true ∧ m j + t j = k then (b j : ZMod p) else 0
  have hH' : map PadicInt.toZMod H ≠ 0 := by
    intro hz
    apply hH
    apply ρ.injective
    rw [show ρ (baseReduction σ p H) = _ from residueFieldEquiv_baseReduction H,hz,map_zero,map_zero]
  apply fraction_obstruction_derivative i c _ _ hH'
  refine ⟨ρ v, ?_⟩
  have hsum (j : σ) : ρ (if active j = true ∧ m j + t j = k then (b j : K σ p) *
      (baseReduction σ p (X j : A σ p) / baseReduction σ p (X j : A σ p)^p) else 0) =
       algebraMap (MvPolynomial σ (ZMod p)) _ (C (c j)) *
        (algebraMap (MvPolynomial σ (ZMod p)) _ (X j) /
         (algebraMap (MvPolynomial σ (ZMod p)) _ (X j))^p) := by
    by_cases hc : active j = true ∧ m j + t j = k
    · rw [if_pos hc, show c j = (b j : ZMod p) from if_pos hc,
          map_mul,map_div₀,map_pow,map_natCast,
          show ρ (baseReduction σ p (X j : A σ p)) = _ from residueFieldEquiv_baseReduction (X j),
          map_X,map_natCast C,map_natCast]
    · rw [if_neg hc, show c j = 0 from if_neg hc,map_zero,map_zero,map_zero,zero_mul]
  change v^p = (∑ j, if active j = true ∧ m j + t j = k then (b j : K σ p) *
      (baseReduction σ p (X j : A σ p) / baseReduction σ p (X j : A σ p)^p) else 0) +
      baseReduction σ p D / (baseReduction σ p H)^p +
      (if p=2 then (baseReduction σ p D / (baseReduction σ p H)^p)^2 else 0) at hv
  have hv' := congrArg ρ hv
  simp only [map_pow,map_add,map_sum,map_div₀] at hv'
  simp_rw [hsum] at hv'
  rw [show ρ (baseReduction σ p H) = _ from residueFieldEquiv_baseReduction H,
      show ρ (baseReduction σ p D) = _ from residueFieldEquiv_baseReduction D] at hv'
  split at hv' <;> rename_i hp2
  · simpa only [hp2,if_true,map_pow,map_div₀,
      show ρ (baseReduction σ p H) = _ from residueFieldEquiv_baseReduction H,
      show ρ (baseReduction σ p D) = _ from residueFieldEquiv_baseReduction D] using hv'
  · simpa only [hp2, if_false, map_zero] using hv'

#print axioms polynomial_candidate_derivative
end ArithmeticJet.LocalizedModel

