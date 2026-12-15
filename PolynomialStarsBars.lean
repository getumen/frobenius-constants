import PolynomialCoefficientCount
import Mathlib.Data.Sym.Card

namespace ArithmeticJet.LocalizedModel
open Multiset MvPolynomial
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

private theorem split_option_multiset (s : Multiset (Option σ)) :
    (s.filterMap id).map some + Multiset.replicate (s.count none) none = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    cases a with
    | none => simpa [Multiset.replicate_succ, add_cons] using congrArg (fun s => none ::ₘ s) ih
    | some x => simpa using congrArg (fun s => some x ::ₘ s) ih

private theorem forget_slack (s : Multiset σ) (j : ℕ) :
    ((s.map some) + Multiset.replicate j (none : Option σ)).filterMap id = s := by
  induction j with
  | zero => simp [Multiset.filterMap_map,Multiset.filterMap_some]
  | succ j ih => simpa [Multiset.replicate_succ,add_cons] using ih

private noncomputable def starsBars (N : ℕ) : Exponents σ N ≃ Sym (Option σ) N := by
  let fw (a : Exponents σ N) : Sym (Option σ) N :=
    ⟨a.val.toMultiset.map some + Multiset.replicate (N-a.val.toMultiset.card) none,by
     simp only [Multiset.card_add,Multiset.card_map,Multiset.card_replicate,Finsupp.card_toMultiset]
     exact Nat.add_sub_of_le a.property⟩
  let bw (s : Sym (Option σ) N) : Exponents σ N :=
    ⟨(s.val.filterMap id).toFinsupp,by
      change ((s.val.filterMap id).toFinsupp.sum (fun _ => id)) ≤ N
      rw [Multiset.toFinsupp_sum_eq]
      have hs := congrArg Multiset.card (split_option_multiset s.val)
      rw [Multiset.card_add,Multiset.card_map,Multiset.card_replicate,s.property] at hs
      omega⟩
  refine ⟨fw,bw,?_,?_⟩
  · intro a
    apply Subtype.ext
    simp only [fw, bw, forget_slack, Finsupp.toMultiset_toFinsupp]
  · intro s
    apply Subtype.ext
    change ((s.val.filterMap id).toFinsupp.toMultiset).map some +
      Multiset.replicate (N-((s.val.filterMap id).toFinsupp.toMultiset).card) none = s.val
    rw [Multiset.toFinsupp_toMultiset]
    have hs := congrArg Multiset.card (split_option_multiset s.val)
    rw [Multiset.card_add,Multiset.card_map,Multiset.card_replicate,s.property] at hs
    rw [show N-(s.val.filterMap id).card = s.val.count none by omega]
    exact split_option_multiset s.val

theorem card_exponents (N : ℕ) :
    Nat.card (Exponents σ N) = Nat.choose (N + Fintype.card σ) N := by
  rw [Nat.card_congr (starsBars (σ:=σ) N), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_option]
  congr 1
  omega

variable {p : ℕ} [Fact p.Prime]

/-- The closed count of nonzero degree-bounded diagonal normal forms. Add one
for the zero residue. Set all coordinates inactive for the standard lift. -/
theorem card_degree_bounded_diagonal_choose (k : ℕ)
    (m : σ → ℕ) (hm : ∀ i, 0 < m i) (active : σ → Bool) (D : ℕ) :
    Nat.card {f : MvPolynomial σ (ZMod p) // f ≠ 0 ∧
      PolynomialDiagonalNormal k m active f ∧ f.totalDegree ≤ D} =
    ∑ a : AdmissibleIndices σ p k m active D,
      (let N := (D-(∑ i, (a.val i).val))/p^(k-1)
       p ^ Nat.choose (N + Fintype.card σ) N - 1) := by
  rw [card_degree_bounded_diagonal_normal k m hm active D]
  simp_rw [card_exponents]

theorem card_all_degree_bounded_diagonal_choose (k : ℕ)
    (m : σ → ℕ) (hm : ∀ i, 0 < m i) (active : σ → Bool) (D : ℕ) :
    Nat.card {f : MvPolynomial σ (ZMod p) //
      PolynomialDiagonalNormal k m active f ∧ f.totalDegree ≤ D} =
    1 + ∑ a : AdmissibleIndices σ p k m active D,
      (let N := (D-(∑ i, (a.val i).val))/p^(k-1)
       p ^ Nat.choose (N + Fintype.card σ) N - 1) := by
  classical
  let S := {f : MvPolynomial σ (ZMod p) //
      PolynomialDiagonalNormal k m active f ∧ f.totalDegree ≤ D}
  let T := {f : MvPolynomial σ (ZMod p) // f ≠ 0 ∧
      PolynomialDiagonalNormal k m active f ∧ f.totalDegree ≤ D}
  let z : S := ⟨0,⟨0,0,by simp [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]⟩,by simp⟩
  let funA : Option T → S := fun o => o.elim z (fun t => ⟨t.val,t.property.2⟩)
  let funB : S → Option T := fun s => if h : s.val = 0 then none else some ⟨s.val,h,s.property⟩
  let e : Option T ≃ S := ⟨funA,funB,by
      intro o; cases o with
      | none => simp [funA,funB,z]
      | some t => simp [funA,funB,t.property.1],
    by
      intro s
      by_cases h : s.val = 0
      · simp only [funA,funB,dif_pos h,Option.elim_none]
        exact Subtype.ext h.symm
      · simp [funA,funB,h]⟩
  letI : Finite T := by
    let i : T → DegreeBounded σ p D := fun t => ⟨t.val,t.property.2.2⟩
    exact Finite.of_injective i (fun a b h => Subtype.ext (congrArg (fun x : DegreeBounded σ p D => x.val) h))
  letI := Fintype.ofFinite T
  have ho : Nat.card (Option T) = Nat.card T + 1 := by
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_option (α := T)
  rw [Nat.card_congr e.symm,ho,Nat.add_comm]
  exact congrArg (1 + ·) (card_degree_bounded_diagonal_choose k m hm active D)

#print axioms card_all_degree_bounded_diagonal_choose
#print axioms card_degree_bounded_diagonal_choose
#print axioms card_exponents
end ArithmeticJet.LocalizedModel
