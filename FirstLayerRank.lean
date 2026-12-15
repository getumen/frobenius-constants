import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace ArithmeticJet.FirstLayer
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
universe v w
variable {V : Type v} [AddCommGroup V] [Module K V]
variable [Algebra (ZMod p) K] [Module (ZMod p) V] [IsScalarTower (ZMod p) K V]
theorem independent_over_field
    (T : V →ₛₗ[frobenius K p] V) {n : ℕ} (v : Fin n → V)
    (hv : ∀ i, T (v i) = v i) (hli : LinearIndependent (ZMod p) v) :
    LinearIndependent K v := by
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    rw [linearIndependent_fin_succ] at hli ⊢
    have hi := ih (Fin.tail v) (fun i => hv i.succ) hli.1
    refine ⟨hi, ?_⟩
    intro hm
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
    have ht := congrArg T ha
    simp only [map_sum, map_smulₛₗ, frobenius_def] at ht
    simp only [show ∀ i : Fin n, T (Fin.tail v i) = Fin.tail v i from fun i => hv i.succ, hv] at ht
    rw [← ha] at ht
    have hac := hi.eq_coords_of_eq ht
    have hb (i : Fin n) : ∃ b : ZMod p, algebraMap (ZMod p) K b = a i := by
      have hh := (Subfield.mem_bot_iff_pow_eq_self K p).2 (hac i)
      rw [← ZMod.fieldRange_castHom_eq_bot p] at hh
      change ∃ b : ZMod p, ZMod.castHom (dvd_refl p) K b = a i at hh
      obtain ⟨b, hb⟩ := hh
      refine ⟨b, ?_⟩
      rwa [show algebraMap (ZMod p) K = ZMod.castHom (dvd_refl p) K from Subsingleton.elim _ _]
    choose b hb using hb
    apply hli.2
    refine (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mpr ⟨b, ?_⟩
    convert ha using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← hb i, algebraMap_smul K]

theorem independent_over_field_any (T : V →ₛₗ[frobenius K p] V)
    {ι : Type*} (v : ι → V) (hv : ∀ i, T (v i) = v i)
    (hli : LinearIndependent (ZMod p) v) : LinearIndependent K v := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let e := Fintype.equivFin s
  apply (linearIndependent_equiv e.symm).mp
  exact independent_over_field T _ (fun i => hv (e.symm i).val)
    (hli.comp _ (Subtype.val_injective.comp e.symm.injective))

theorem fixed_space_rank_le {W : Type w} [AddCommGroup W] [Module (ZMod p) W]
    (T : V →ₛₗ[frobenius K p] V) (j : W →ₗ[ZMod p] V)
    (hj : Function.Injective j) (ht : ∀ w, T (j w) = j w) :
    Cardinal.lift.{v, w} (Module.rank (ZMod p) W) ≤
      Cardinal.lift.{w, v} (Module.rank K V) := by
  let b := Module.Free.chooseBasis (ZMod p) W
  have hi := independent_over_field_any T (j ∘ b) (fun i => ht (b i))
    (b.linearIndependent.map' j (LinearMap.ker_eq_bot.mpr hj))
  have hb := congrArg (Cardinal.lift.{v,w}) b.mk_eq_rank''
  exact hb.symm.le.trans hi.cardinal_lift_le_rank

theorem fixed_space_finite_and_finrank_le {W : Type w} [AddCommGroup W] [Module (ZMod p) W]
    [Module.Finite K V] (T : V →ₛₗ[frobenius K p] V) (j : W →ₗ[ZMod p] V)
    (hj : Function.Injective j) (ht : ∀ w, T (j w) = j w) :
    Module.Finite (ZMod p) W ∧ Module.finrank (ZMod p) W ≤ Module.finrank K V := by
  have hr := fixed_space_rank_le T j hj ht
  have hV : Module.rank K V < Cardinal.aleph0 := Module.rank_lt_aleph0_iff.mpr inferInstance
  have hV' : Cardinal.lift.{w,v} (Module.rank K V) < Cardinal.aleph0 := by simpa using hV
  have hW : Module.rank (ZMod p) W < Cardinal.aleph0 := by
    have hh := hr.trans_lt hV'
    simpa using hh
  exact ⟨Module.rank_lt_aleph0_iff.mp hW, by
    simpa [Module.finrank] using Cardinal.toNat_le_toNat hr hV'⟩

def matrixFrobenius {ι : Type*} [Fintype ι] (A : Matrix ι ι K) :
    (ι → K) →ₛₗ[frobenius K p] (ι → K) :=
  A.mulVecLin.comp
    { toFun := fun x i => frobenius K p (x i)
      map_add' := fun x y => funext fun i => map_add (frobenius K p) (x i) (y i)
      map_smul' := fun a x => funext fun i => map_mul (frobenius K p) a (x i) }

omit [Algebra (ZMod p) K] in
@[simp] theorem matrixFrobenius_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι K)
    (x : ι → K) : matrixFrobenius (p := p) A x = A.mulVec (fun i => x i ^ p) := rfl
#print axioms fixed_space_finite_and_finrank_le
end ArithmeticJet.FirstLayer
