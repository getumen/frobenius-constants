import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Data.ZMod.Basic

namespace ArithmeticJet.CyclicLimit

variable (p : ℕ) [Fact p.Prime]
local instance (n : ℕ) : NeZero (p^n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

abbrev C (n : ℕ) := ZMod (p^n)

def step (u v : ℕ) (_ : u ≤ v) (x : C p u) : C p v :=
  (p^(v-u) * x.val : ℕ)

theorem step_val {u v : ℕ} (h : u ≤ v) (x : C p u) :
    (step p u v h x).val = p^(v-u) * x.val := by
  apply ZMod.val_natCast_of_lt
  have hh := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x)
    (pow_pos (Fact.out : p.Prime).pos (v-u))
  rwa [← pow_add, Nat.sub_add_cancel h] at hh

theorem step_self (u : ℕ) (x : C p u) : step p u u le_rfl x = x := by
  simp [step]

theorem step_comp {u v w : ℕ} (h : u ≤ v) (h' : v ≤ w) (x : C p u) :
    step p v w h' (step p u v h x) = step p u w (h.trans h') x := by
  change ((p^(w-v) * (step p u v h x).val : ℕ) : C p w) = _
  rw [step_val]
  unfold step
  congr 1
  rw [← mul_assoc, ← pow_add, show w-v+(v-u) = w-u by omega]

theorem step_add {u v : ℕ} (h : u ≤ v) (x y : C p u) :
    step p u v h (x+y) = step p u v h x + step p u v h y := by
  have hpow : p^(v-u)*p^u = p^v := by rw [← pow_add,Nat.sub_add_cancel h]
  unfold step
  rw [ZMod.val_add, ← Nat.cast_add, ← Nat.mul_add]
  have H : p^(v-u) * ((x.val + y.val) % p^u) +
      p^v * ((x.val + y.val) / p^u) = p^(v-u) * (x.val+y.val) := by
    rw [← hpow, mul_assoc, ← Nat.mul_add, Nat.mod_add_div]
  simp only [← H,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]

def stepHom (u v : ℕ) (h : u ≤ v) : C p u →+ C p v where
  toFun := step p u v h
  map_zero' := by simp [step]
  map_add' := step_add p h

instance (l : ℕ → ℕ) (hl : Monotone l) :
    DirectedSystem (fun n => C p (l n))
      (fun i j h => stepHom p (l i) (l j) (hl h)) where
  map_self := fun {i} x => step_self p (l i) x
  map_map := fun {_ _ _} hij hjk x => step_comp p (hl hij) (hl hjk) x

abbrev system (l : ℕ → ℕ) (hl : Monotone l) :=
  DirectLimit (fun n => C p (l n)) (fun i j h => stepHom p (l i) (l j) (hl h))

/-- The Prüfer p-group, defined by its usual ascending cyclic direct system
with the map from order p^n to order p^(n+1) sending a digit to p times it. -/
abbrev Prufer := system p id monotone_id

noncomputable def systemCongr (l l' : ℕ → ℕ) (hl : Monotone l) (hl' : Monotone l')
    (h : l = l') : system p l hl ≃+ system p l' hl' := by
  subst l'
  exact AddEquiv.refl _

/-- A tower stopped at length r has colimit the terminal cyclic factor. -/
noncomputable def finiteFactor (r : ℕ) :
    system p (fun n => min n r) (fun _ _ h => min_le_min_right _ h) ≃+ C p r := by
  let l (n : ℕ) := min n r
  let h₁ : Monotone l := fun _ _ h => min_le_min_right _ h
  let f (i j : ℕ) (h : i ≤ j) := stepHom p (l i) (l j) (h₁ h)
  let H (i : ℕ) := stepHom p (l i) r (min_le_right _ _)
  let C₀ : DirectLimit (fun i => C p (l i)) f →+ C p r := {
    toFun := DirectLimit.lift f (fun i => H i) (fun i j h x => (step_comp p (h₁ h) (min_le_right _ _) x).symm)
    map_zero' := by rw [DirectLimit.zero_def r, DirectLimit.lift_def]; exact map_zero (H r)
    map_add' := DirectLimit.induction₂ f (fun i x y => by simp only [DirectLimit.add_def, DirectLimit.lift_def, map_add]) }
  apply AddEquiv.ofBijective C₀
  constructor
  · change Function.Injective (DirectLimit.lift f (fun i => H i) (fun i j h x => (step_comp p (h₁ h) (min_le_right _ _) x).symm))
    apply DirectLimit.lift_injective
    intro i x y hh
    have h := congrArg ZMod.val hh
    change (step p (l i) r (min_le_right _ _) x).val = (step p (l i) r (min_le_right _ _) y).val at h
    rw [step_val,step_val] at h
    have hz := Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos _) h
    exact ZMod.val_injective _ hz
  · intro x
    have hr : l r = r := min_self r
    refine ⟨⟦⟨r,(ZMod.ringEquivCongr (congrArg (p^·) hr)).symm x⟩⟧, ?_⟩
    change H r _ = _
    apply_fun ZMod.val using ZMod.val_injective _
    change (step p (l r) r (min_le_right _ _) _).val = _
    rw [step_val, show r-l r=0 by omega, pow_zero, one_mul]
    change ((ZMod.ringEquivCongr (congrArg (p^·) hr)).symm x).val = x.val
    rw [ZMod.ringEquivCongr_symm, ZMod.ringEquivCongr_val]

#print axioms stepHom
#print axioms finiteFactor

end ArithmeticJet.CyclicLimit
