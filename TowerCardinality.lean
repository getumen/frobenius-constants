import GroupTower
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dimension.Finite

namespace ArithmeticJet.GroupTower

variable {G : Type*} [CommGroup G] (p : ℕ) (S : ℕ → Subgroup G)

theorem Q_zero_card : Nat.card (Q p S 0) = 1 := by
  have ho (x : Q p S 0) : x = 1 := by
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
    exact (QuotientGroup.eq_one_iff _).2 ⟨(a:G), by simp⟩
  letI : Subsingleton (Q p S 0) := ⟨fun x y => (ho x).trans (ho y).symm⟩
  letI : Unique (Q p S 0) := uniqueOfSubsingleton 1
  exact Nat.card_unique

theorem firstLayer_pow_one (n : ℕ) (x : V p S n) : x^p = 1 := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  rw [← QuotientGroup.mk_pow]
  exact (QuotientGroup.eq_one_iff _).2 ⟨(a:G), by simp⟩

/-- The quotient V_n is naturally a ZMod p vector space when p is prime. -/
noncomputable def firstLayerModule (n : ℕ) : Module (ZMod p) (Additive (V p S n)) :=
  AddCommGroup.zmodModule (fun x => firstLayer_pow_one p S n x.toMul)

variable (reflect : ∀ (n : ℕ) (x : G), x^p ∈ S (n+1) ↔ x ∈ S n)
variable (inj : Function.Injective (fun x : G => x^p))
include reflect inj

/-- Cardinality of the entire tower from successive first-layer quotients. -/
theorem card_tower_power_sum (r : ℕ → ℕ)
    (hV : ∀ i, Nat.card (V p S (i+1)) = p ^ r i) (n : ℕ) :
    Nat.card (Q p S n) = p ^ (∑ i ∈ Finset.range n, r i) := by
  induction n with
  | zero => simpa using Q_zero_card p S
  | succ n ih =>
    rw [cardinal_succ p S reflect inj, hV, ih, Finset.sum_range_succ, pow_add, Nat.mul_comm]

theorem card_tower_le (hp : 0 < p) (r : ℕ → ℕ) (d : ℕ) (hr : ∀ i, r i ≤ d)
    (hV : ∀ i, Nat.card (V p S (i+1)) = p ^ r i) (n : ℕ) :
    Nat.card (Q p S n) ≤ p ^ (d*n) := by
  rw [card_tower_power_sum p S reflect inj r hV]
  apply Nat.pow_le_pow_right hp
  calc
    (∑ i ∈ Finset.range n, r i) ≤ ∑ _i ∈ Finset.range n, d :=
      Finset.sum_le_sum (fun i _ => hr i)
    _ = d*n := by simp [Nat.mul_comm]

#print axioms card_tower_power_sum
#print axioms card_tower_le

end ArithmeticJet.GroupTower
