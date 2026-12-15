import FullTowerBounds
import TowerCyclicMultiplicity
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Data.Nat.Prime.Basic

open scoped BigOperators
namespace ArithmeticJet.GroupTower

theorem exists_prime_power_cyclic_decomposition (A : Type*) [CommGroup A] [Finite A]
    {p r : ℕ} (hp : p.Prime) (hA : Nat.card A = p ^ r) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ),
      (∀ i, 0 < e i) ∧ Nonempty (A ≃* (∀ i, pCyclic p (e i))) := by
  classical
  obtain ⟨ι, inst, n, hn, ⟨f⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  have hprod : (∏ i, n i) = p ^ r := by
    have H := (Nat.card_congr f.toEquiv).symm.trans hA
    rw [Nat.card_pi] at H
    exact (Finset.prod_congr rfl fun i _ => by
      change n i = Nat.card (ZMod (n i))
      rw [Nat.card_zmod]).trans H
  have hex (i : ι) : ∃ e ≤ r, n i = p ^ e := by
    apply (Nat.dvd_prime_pow hp).mp
    rw [← hprod]
    exact Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  choose e he hen using hex
  refine ⟨ι, inst, e, ?_, ⟨f.trans (MulEquiv.piCongrRight fun i =>
    AddEquiv.toMultiplicative ((ZMod.ringEquivCongr (hen i)).toAddEquiv))⟩⟩
  intro i
  by_contra! hz
  have hh : e i = 0 := Nat.eq_zero_of_le_zero hz
  have H := hn i
  rw [hen i, hh, pow_zero] at H
  exact (lt_irrefl _ H)

#print axioms exists_prime_power_cyclic_decomposition
end ArithmeticJet.GroupTower

namespace ArithmeticJet.FirstLayer
open ArithmeticJet.GroupTower ArithmeticJet.LocalizedModel

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime]

theorem paper_cyclic_factors (B : σ → A σ p) (N : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ),
      (∀ i, 0 < e i) ∧
      Nonempty (Q p (firstLayerSubgroup B) N ≃* (∀ i, pCyclic p (e i))) ∧
      ∀ j < N, (Finset.univ.filter fun i => j < e i).card =
        paper_V_dimension B (j + 1) := by
  letI := (paper_Q_finite_bounds B N).1
  obtain ⟨ι, inst, e, he, ⟨f⟩⟩ := exists_prime_power_cyclic_decomposition
    (Q p (firstLayerSubgroup B) N) (Fact.out : p.Prime) (paper_Q_card B N)
  refine ⟨ι, inst, e, he, ⟨f⟩, ?_⟩
  intro j hj
  obtain ⟨n, rfl⟩ : ∃ n, N = (j + 1) + n := ⟨N - (j + 1), by omega⟩
  exact tower_cyclic_factor_count p (firstLayerSubgroup B)
    (Fact.out : p.Prime).two_le
    (solvesSubgroup_reflect σ p _ (localizedLift_residue σ p _ _))
    (residue_power_inj σ p) e j n _ f (paper_V_card B j)

#print axioms paper_cyclic_factors
end ArithmeticJet.FirstLayer
