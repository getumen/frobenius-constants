import FirstLayerQuotient
import TowerCardinality

namespace ArithmeticJet.GroupTower

variable {G : Type*} [CommGroup G] (p : ℕ) (S : ℕ → Subgroup G)

def firstLayerInclusion {n m : ℕ} (h : S n ≤ S m) : V p S n →* V p S m :=
  QuotientGroup.map _ _ (Subgroup.inclusion h) (by intro x hx; exact hx)

theorem firstLayerInclusion_inj {n m : ℕ} (h : S n ≤ S m) :
    Function.Injective (firstLayerInclusion p S h) := by
  apply (injective_iff_map_eq_one _).2
  intro x hx
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  have ha : QuotientGroup.mk ((Subgroup.inclusion h) a) = (1 : V p S m) := hx
  have hz := (QuotientGroup.eq_one_iff ((Subgroup.inclusion h) a)).1 ha
  exact (QuotientGroup.eq_one_iff a).2 hz

end ArithmeticJet.GroupTower

namespace ArithmeticJet.FirstLayer
open ArithmeticJet.GroupTower ArithmeticJet.LocalizedModel

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime]

noncomputable def paper_V_dimension (B : σ → A σ p) (n : ℕ) : ℕ :=
  letI := firstQuotient_module (p := p) (firstLayerSubgroup B) n
  Module.finrank (ZMod p) (Additive (V p (firstLayerSubgroup B) n))

theorem solSubgroup_antitone (B : σ → A σ p) : Antitone (firstLayerSubgroup B) := by
  apply antitone_nat_of_succ_le
  intro n
  exact solvesSubgroup_descending σ p _ n

theorem paper_V_dimension_le (B : σ → A σ p) (n : ℕ) :
    paper_V_dimension B (n+1) ≤ paper_V_dimension B 1 := by
  let S := firstLayerSubgroup B
  letI := firstQuotient_module (p := p) S (n+1)
  letI := firstQuotient_module (p := p) S 1
  letI : Module.Finite (ZMod p) (Additive (V p S 1)) := (paper_first_layer_dimension B).1
  have hs : S (n+1) ≤ S 1 := solSubgroup_antitone B (by omega)
  let f₀ : Additive (V p S (n+1)) →+ Additive (V p S 1) :=
    (firstLayerInclusion p S hs).toAdditive
  let f : Additive (V p S (n+1)) →ₗ[ZMod p] Additive (V p S 1) :=
    AddMonoidHom.toZModLinearMap p f₀
  exact LinearMap.finrank_le_finrank_of_injective
    (f := f) (firstLayerInclusion_inj p S hs)

theorem paper_V_card (B : σ → A σ p) (n : ℕ) :
    Nat.card (V p (firstLayerSubgroup B) (n+1)) = p ^ paper_V_dimension B (n+1) := by
  classical
  let S := firstLayerSubgroup B
  letI := firstQuotient_module (p := p) S (n+1)
  letI : Finite (V p S 1) := (paper_first_layer_finite_card B).1
  have hs : S (n+1) ≤ S 1 := solSubgroup_antitone B (by omega)
  letI : Finite (Additive (V p S (n+1))) :=
    Finite.of_injective (firstLayerInclusion p S hs) (firstLayerInclusion_inj p S hs)
  letI := Fintype.ofFinite (Additive (V p S (n+1)))
  change Nat.card (Additive (V p S (n+1))) = _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  rfl

theorem paper_Q_card (B : σ → A σ p) (n : ℕ) :
    Nat.card (Q p (firstLayerSubgroup B) n) = p ^ (∑ i ∈ Finset.range n, paper_V_dimension B (i+1)) :=
  card_tower_power_sum p (firstLayerSubgroup B) (solvesSubgroup_reflect σ p _
    (localizedLift_residue σ p _ _)) (residue_power_inj σ p) (fun i => paper_V_dimension B (i+1))
    (paper_V_card B) n

theorem paper_Q_finite_bounds (B : σ → A σ p) (n : ℕ) :
    Finite (Q p (firstLayerSubgroup B) n) ∧
      Nat.card (Q p (firstLayerSubgroup B) n) ≤ p ^ (paper_V_dimension B 1 * n) ∧
      p ^ (paper_V_dimension B 1 * n) ≤ p ^ (Fintype.card σ * n) := by
  refine ⟨?_,?_,?_⟩
  · apply Nat.finite_of_card_ne_zero
    rw [paper_Q_card]
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  · exact card_tower_le p (firstLayerSubgroup B) (solvesSubgroup_reflect σ p _
      (localizedLift_residue σ p _ _)) (residue_power_inj σ p) (Fact.out : p.Prime).pos
        (fun i => paper_V_dimension B (i+1)) _ (paper_V_dimension_le B) (paper_V_card B) n
  · exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (Nat.mul_le_mul_right n (paper_first_layer_dimension B).2)

#print axioms paper_Q_card
#print axioms paper_Q_finite_bounds

end ArithmeticJet.FirstLayer
