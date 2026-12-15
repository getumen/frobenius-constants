import GroupTower
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace ArithmeticJet.GroupTower

/-- In a product of cyclic p-groups, the increment of the torsion exponent
is the number of cyclic factors whose exponent reaches the new level. -/
theorem sum_min_succ {ι : Type*} [Fintype ι] (e : ι → ℕ) (j : ℕ) :
    (∑ i, min (j + 1) (e i)) =
      (∑ i, min j (e i)) + (Finset.univ.filter fun i => j < e i).card := by
  classical
  calc
    (∑ i, min (j + 1) (e i)) =
        ∑ i, (min j (e i) + if j < e i then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      split <;> omega
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]

/-- A torsion cardinality recurrence determines all cyclic multiplicities
once the two torsion cardinalities are expressed in terms of cyclic factors. -/
theorem cyclic_factor_count {ι : Type*} [Fintype ι] (e : ι → ℕ)
    {p j d : ℕ} (hp : 2 ≤ p)
    (h : p ^ (∑ i, min (j + 1) (e i)) = p ^ d * p ^ (∑ i, min j (e i))) :
    (Finset.univ.filter fun i => j < e i).card = d := by
  rw [sum_min_succ e j, ← pow_add] at h
  have he := Nat.pow_right_injective hp h
  omega

#print axioms cyclic_factor_count


abbrev pCyclic (p e : ℕ) := Multiplicative (ZMod (p ^ e))

abbrev PowKer (A : Type*) [CommGroup A] (m : ℕ) :=
  (powMonoidHom m : A →* A).ker

private theorem card_pCyclic_powKer {p : ℕ} (hp : 0 < p) (e j : ℕ) :
    Nat.card (PowKer (pCyclic p e) (p ^ j)) = p ^ min j e := by
  letI : NeZero (p ^ e) := ⟨ne_of_gt (pow_pos hp e)⟩
  rw [IsCyclic.card_powMonoidHom_ker]
  change (Nat.card (ZMod (p ^ e))).gcd (p ^ j) = _
  rw [Nat.card_zmod]
  rcases le_total j e with h | h
  · rw [min_eq_left h, Nat.gcd_eq_right_iff_dvd.mpr (pow_dvd_pow p h)]
  · rw [min_eq_right h, Nat.gcd_eq_left_iff_dvd.mpr (pow_dvd_pow p h)]

noncomputable def piPowKerEquiv {ι : Type*} (A : ι → Type*) [∀ i, CommGroup (A i)]
    (m : ℕ) : PowKer (∀ i, A i) m ≃ (∀ i, PowKer (A i) m) where
  toFun x i := ⟨x.val i, congrFun x.property i⟩
  invFun f := ⟨fun i => (f i).val, funext fun i => (f i).property⟩
  left_inv x := Subtype.ext rfl
  right_inv f := by funext i; exact Subtype.ext rfl

theorem card_product_torsion {ι : Type*} [Fintype ι] (e : ι → ℕ)
    {p : ℕ} (hp : 0 < p) (j : ℕ) :
    Nat.card (PowKer (∀ i, pCyclic p (e i)) (p ^ j)) =
      p ^ (∑ i, min j (e i)) := by
  rw [Nat.card_congr (piPowKerEquiv _ _), Nat.card_pi]
  simp_rw [card_pCyclic_powKer hp]
  exact Finset.prod_pow_eq_pow_sum _ _ _


noncomputable def powKerEquiv {A B : Type*} [CommGroup A] [CommGroup B]
    (f : A ≃* B) (m : ℕ) : PowKer A m ≃ PowKer B m where
  toFun x := ⟨f x.val, by
    change f x.val ^ m = 1
    rw [← map_pow, show x.val ^ m = 1 from x.property, map_one]⟩
  invFun x := ⟨f.symm x.val, by
    change f.symm x.val ^ m = 1
    rw [← map_pow, show x.val ^ m = 1 from x.property, map_one]⟩
  left_inv x := Subtype.ext (f.symm_apply_apply _)
  right_inv x := Subtype.ext (f.apply_symm_apply _)

theorem cyclic_factor_count_of_equiv {A : Type*} [CommGroup A]
    {ι : Type*} [Fintype ι] (e : ι → ℕ)
    {p j d : ℕ} (hp : 2 ≤ p) (f : A ≃* (∀ i, pCyclic p (e i)))
    (h : Nat.card (PowKer A (p ^ (j + 1))) =
      p ^ d * Nat.card (PowKer A (p ^ j))) :
    (Finset.univ.filter fun i => j < e i).card = d := by
  apply cyclic_factor_count e hp
  rw [Nat.card_congr (powKerEquiv f (p ^ (j + 1))),
    Nat.card_congr (powKerEquiv f (p ^ j)), card_product_torsion e (by omega : 0 < p),
    card_product_torsion e (by omega : 0 < p)] at h
  exact h

#print axioms cyclic_factor_count_of_equiv


theorem tower_cyclic_factor_count {G : Type*} [CommGroup G]
    (p : ℕ) (S : ℕ → Subgroup G) (hp : 2 ≤ p)
    (reflect : ∀ (n : ℕ) (x : G), x ^ p ∈ S (n + 1) ↔ x ∈ S n)
    (inj : Function.Injective (fun x : G => x ^ p))
    {ι : Type*} [Fintype ι] (e : ι → ℕ) (j n d : ℕ)
    (f : Q p S ((j + 1) + n) ≃* (∀ i, pCyclic p (e i)))
    (hd : Nat.card (V p S (j + 1)) = p ^ d) :
    (Finset.univ.filter fun i => j < e i).card = d := by
  apply cyclic_factor_count_of_equiv e hp f
  have h₁ : Nat.card (PowKer (Q p S ((j + 1) + n)) (p ^ (j + 1))) =
      Nat.card (Q p S (j + 1)) :=
    Nat.card_congr (torsionEquiv p S reflect inj (j + 1) n).symm.toEquiv
  have h₀ : Nat.card (PowKer (Q p S ((j + 1) + n)) (p ^ j)) =
      Nat.card (Q p S j) := by
    rw [show (j + 1) + n = j + (n + 1) by omega]
    exact Nat.card_congr (torsionEquiv p S reflect inj j (n + 1)).symm.toEquiv
  rw [h₁, h₀, cardinal_succ p S reflect inj, hd]

#print axioms tower_cyclic_factor_count

end ArithmeticJet.GroupTower
