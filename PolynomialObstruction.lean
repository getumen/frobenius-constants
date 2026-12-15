import PaperObstruction
import RationalReduction

namespace ArithmeticJet.LocalizedModel
open MvPolynomial ArithmeticJet.Diagonal

variable {σ : Type*} {p : ℕ} [Fact p.Prime]

/-- Polynomial-coordinate statement of the localized diagonal obstruction. -/
theorem polynomial_diagonal_obstruction [Fintype σ]
    (k : ℕ) (hk : 2 ≤ k) (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i)
    (active : σ → Bool) (b : σ → ℕ)
    (H D : A σ p)
    (hH : baseReduction σ p H ≠ 0)
    (hD : diagonalPhi p m active H - H ^ p = (p : A σ p) * D) :
    let t (i : σ) := if active i then k - m i else 0
    let f := (∏ i, baseReduction σ p (X i : A σ p) ^ (p ^ t i * b i)) *
      (baseReduction σ p H) ^ (p ^ (k-1))
    let B := MvPolynomial σ (ZMod p)
    let emb := algebraMap B (FractionRing B)
    let h := emb (MvPolynomial.map PadicInt.toZMod H)
    let W := emb (MvPolynomial.map PadicInt.toZMod D) / h^p
    let Xbar (i : σ) := emb (X i)
    SolvesAt σ p (diagonalLocal m (fun i => by have := hm i; omega) active) (k+1) f ↔
      ∃ z : FractionRing B, z^p =
        (∑ i, if active i = true ∧ m i + t i = k
          then (b i : FractionRing B) * (Xbar i / Xbar i ^ p) else 0) +
          W + (if p = 2 then W^2 else 0) := by
  classical
  dsimp only
  let a := algebraMap (A σ p) (R σ p)
  let u : (R σ p)ˣ :=
    IsUnit.unit ((IsLocalRing.residue_ne_zero_iff_isUnit (a H)).mp hH)
  have hu : (u : R σ p) = a H := IsUnit.unit_spec _
  have hD' : diagonalLocal m (fun i => by have := hm i; omega) active (u : R σ p) -
      (u : R σ p)^p = (p : R σ p) * a D := by
    rw [hu, show diagonalLocal m (fun i => by have := hm i; omega) active (a H) =
      a (diagonalPhi p m active H) by exact Localization.localRingHom_to_map _ _ _ _ _]
    simpa only [map_sub,map_pow,map_mul,map_natCast] using congrArg a hD
  have hc := paper_diagonal_obstruction k hk m hm active b u (a D) hD'
  dsimp only at hc
  rw [hu] at hc
  change SolvesAt σ p _ _ _ ↔ _ at hc
  refine hc.trans ?_
  let e := residueFieldEquiv σ p
  have hmap (F : A σ p) : e (reduction σ p (a F)) =
      algebraMap (MvPolynomial σ (ZMod p)) (FractionRing (MvPolynomial σ (ZMod p)))
        (MvPolynomial.map PadicInt.toZMod F) :=
    residueFieldEquiv_baseReduction F
  have hebase (F : A σ p) : e (baseReduction σ p F) =
      algebraMap (MvPolynomial σ (ZMod p)) (FractionRing (MvPolynomial σ (ZMod p)))
        (MvPolynomial.map PadicInt.toZMod F) := residueFieldEquiv_baseReduction F
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨e z, ?_⟩
    have he := congrArg e hz
    simpa only [map_pow,map_add,map_sum,apply_ite,map_mul,map_div₀,map_natCast,map_zero,
      hebase,map_X,hmap] using he
  · rintro ⟨z,hz⟩
    refine ⟨e.symm z, e.injective ?_⟩
    simpa only [map_pow,map_add,map_sum,apply_ite,map_mul,map_div₀,map_natCast,map_zero,
      hebase,map_X,hmap,RingEquiv.apply_symm_apply] using hz

#print axioms polynomial_diagonal_obstruction

end ArithmeticJet.LocalizedModel
