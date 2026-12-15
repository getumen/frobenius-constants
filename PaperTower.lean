
import GroupTower
import PaperReflection
import Mathlib.Algebra.CharP.Reduced

namespace ArithmeticJet.LocalizedModel
open ArithmeticJet.GroupTower
variable (σ : Type*) (p : ℕ) [Fact p.Prime]

private noncomputable def unitEqualizer (Φ : R σ p →+* R σ p) (k : ℕ) :
    Subgroup (R σ p)ˣ :=
  let N : Ideal (R σ p) := Ideal.span {((p : R σ p)^k)}
  let q := Units.map (Ideal.Quotient.mk N).toMonoidHom
  MonoidHom.eqLocus (q.comp (Units.map Φ.toMonoidHom)) (q.comp (powMonoidHom p))

private theorem unitEqualizer_iff (Φ : R σ p →+* R σ p) (k : ℕ) (u : (R σ p)ˣ) :
    u ∈ unitEqualizer σ p Φ k ↔ (p : R σ p)^k ∣ Φ (u : R σ p) - (u : R σ p)^p := by
  let N : Ideal (R σ p) := Ideal.span {((p : R σ p)^k)}
  let q := Ideal.Quotient.mk N
  change (Units.map q.toMonoidHom (Units.map Φ.toMonoidHom u) =
    Units.map q.toMonoidHom (u^p)) ↔ _
  rw [← Units.val_inj]
  change q (Φ (u : R σ p)) = q ((u^p : (R σ p)ˣ) : R σ p) ↔ _
  rw [Units.val_pow_eq_pow_val, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]

/-- The actual tower of unit residue subgroups, indexed so n is precision n+1. -/
noncomputable def SolvesSubgroup (Φ : R σ p →+* R σ p) (n : ℕ) :
    Subgroup (K σ p)ˣ :=
  (unitEqualizer σ p Φ (n+1)).map (Units.map (reduction σ p).toMonoidHom)

theorem solvesSubgroup_iff (Φ : R σ p →+* R σ p) (n : ℕ) (g : (K σ p)ˣ) :
    g ∈ SolvesSubgroup σ p Φ n ↔ SolvesAt σ p Φ (n+1) (g : K σ p) := by
  constructor
  · rintro ⟨u,hu,hg⟩
    exact ⟨u,u.isUnit,congrArg Units.val hg,(unitEqualizer_iff σ p Φ (n+1) u).1 hu⟩
  · rintro ⟨F,⟨u,hu⟩,hr,hh⟩
    subst F
    exact ⟨u,(unitEqualizer_iff σ p Φ (n+1) u).2 hh,Units.ext hr⟩

theorem solvesSubgroup_reflect (Φ : R σ p →+* R σ p)
    (hΦ : ∀ F, reduction σ p (Φ F) = reduction σ p F ^ p)
    (n : ℕ) (g : (K σ p)ˣ) :
    g^p ∈ SolvesSubgroup σ p Φ (n+1) ↔ g ∈ SolvesSubgroup σ p Φ n := by
  rw [solvesSubgroup_iff, solvesSubgroup_iff]
  simpa only [Units.val_pow_eq_pow_val] using
    localized_power_reflection σ p Φ hΦ n (g : K σ p) g.ne_zero

theorem residue_power_inj : Function.Injective (fun g : (K σ p)ˣ => g^p) := by
  intro u v h
  apply Units.ext
  exact frobenius_inj (K σ p) p (congrArg Units.val h)

theorem paper_exact_range (Φ : R σ p →+* R σ p)
    (hΦ : ∀ F, reduction σ p (Φ F) = reduction σ p F ^ p) (n : ℕ) :
    (shift p (SolvesSubgroup σ p Φ) (solvesSubgroup_reflect σ p Φ hΦ) n 1).range =
      (lower p (SolvesSubgroup σ p Φ) n).ker :=
  exact_range _ _ _ _

noncomputable def paper_torsionEquiv (Φ : R σ p →+* R σ p)
    (hΦ : ∀ F, reduction σ p (Φ F) = reduction σ p F ^ p) (n j : ℕ) :
    Q p (SolvesSubgroup σ p Φ) n ≃* Torsion p (SolvesSubgroup σ p Φ) n j :=
  torsionEquiv p _ (solvesSubgroup_reflect σ p Φ hΦ) (residue_power_inj σ p) n j

#print axioms paper_exact_range
#print axioms paper_torsionEquiv



theorem solvesSubgroup_descending (Φ : R σ p →+* R σ p) (n : ℕ) :
    SolvesSubgroup σ p Φ (n+1) ≤ SolvesSubgroup σ p Φ n := by
  intro g hg
  obtain ⟨F, hu, hr, hh⟩ := (solvesSubgroup_iff σ p Φ _ _).1 hg
  exact (solvesSubgroup_iff σ p Φ _ _).2
    ⟨F, hu, hr, (pow_dvd_pow (p : R σ p) (by omega)).trans hh⟩

theorem paper_shift_injective (Φ : R σ p →+* R σ p)
    (hΦ : ∀ F, reduction σ p (Φ F) = reduction σ p F ^ p) (n j : ℕ) :
    Function.Injective (shift p (SolvesSubgroup σ p Φ) (solvesSubgroup_reflect σ p Φ hΦ) n j) :=
  shift_injective p _ _ (residue_power_inj σ p) n j

theorem paper_lower_surjective (Φ : R σ p →+* R σ p) (n : ℕ) :
    Function.Surjective (lower p (SolvesSubgroup σ p Φ) n) :=
  lower_surjective _ _ _

theorem paper_cardinal_succ (Φ : R σ p →+* R σ p)
    (hΦ : ∀ F, reduction σ p (Φ F) = reduction σ p F ^ p) (n : ℕ) :
    Nat.card (Q p (SolvesSubgroup σ p Φ) (n+1)) =
      Nat.card (V p (SolvesSubgroup σ p Φ) (n+1)) * Nat.card (Q p (SolvesSubgroup σ p Φ) n) :=
  cardinal_succ _ _ (solvesSubgroup_reflect σ p Φ hΦ) (residue_power_inj σ p) n

#print axioms paper_shift_injective
#print axioms paper_lower_surjective
#print axioms paper_cardinal_succ

end ArithmeticJet.LocalizedModel
