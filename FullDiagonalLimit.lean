import DiagonalTransition
import ProductDirectLimit
import PruferLimit

namespace ArithmeticJet.LocalizedModel
open ArithmeticJet.GroupTower ArithmeticJet.CyclicLimit

set_option synthInstance.maxHeartbeats 70000
set_option maxHeartbeats 450000

variable {σ : Type*} {p : ℕ} [Fact p.Prime] [Fintype σ]
variable (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i) (active : σ → Bool)

abbrev diagLength (i : σ) (n : ℕ) := diagonalFactorLength (n+1) m active i

omit [Fintype σ] in
theorem diagLength_monotone (i : σ) : Monotone (diagLength m active i) := by
  intro n n' h
  have h' := diagonal_length_monotone m active n (n'-n) i
  rwa [Nat.add_sub_of_le h] at h'

abbrev diagCycStep (i : σ) (u v : ℕ) (h : u ≤ v) :=
  stepHom p (diagLength m active i u) (diagLength m active i v) (diagLength_monotone m active i h)

instance diagCycSystem (i : σ) :
    DirectedSystem (fun n => C p (diagLength m active i n)) (diagCycStep (p := p) m active i · · ·) :=
  inferInstanceAs (DirectedSystem (fun n => C p (diagLength m active i n))
    (fun _ _ h => stepHom p _ _ (diagLength_monotone m active i h)))

abbrev diagQ (n : ℕ) := Additive (Q p
  (diagonalTower (p := p) m (fun i => by have := hm i; omega) active) n)

noncomputable def diagStage (n : ℕ) :
    diagQ (p := p) m hm active n ≃+ (∀ i, C p (diagLength m active i n)) :=
by
  let E := paper_diagonal_cyclic_equiv (p := p) (n+1) (by omega) m hm active
  exact { toFun := fun x => Multiplicative.toAdd (E (Additive.toMul x))
          invFun := fun y => Additive.ofMul (E.symm (Multiplicative.ofAdd y))
          left_inv := fun x => E.symm_apply_apply (Additive.toMul x)
          right_inv := fun y => E.apply_symm_apply (Multiplicative.ofAdd y)
          map_add' := fun x y => E.map_mul (Additive.toMul x) (Additive.toMul y) }

noncomputable abbrev diagQStep :=
  pullbackStep (X := diagQ (p := p) m hm active) (piStep (diagCycStep (p := p) m active)) (diagStage (p := p) m hm active)

theorem diagQStep_is_shift (u j : ℕ) (x : diagQ (p := p) m hm active u) :
    diagQStep (p := p) m hm active u (u+j) (by omega) x =
      Additive.ofMul (shift p _ (diagonalTower_reflect m (fun i => by have := hm i; omega) active) u j (x.toMul)) := by
  have h := paper_diagonal_cyclic_transition (p := p) m hm active u j (diagStage m hm active u x)
  have H : piStep (diagCycStep (p := p) m active) u (u+j) (by omega) (diagStage m hm active u x) =
      diagonalDigitTransition m active u j (diagStage m hm active u x) := rfl
  have hx : (paper_diagonal_cyclic_equiv (p := p) (u+1) (by omega) m hm active).symm
      (Multiplicative.ofAdd (diagStage m hm active u x)) = x.toMul := by
    exact (diagStage m hm active u).symm_apply_apply x
  rw [hx] at h
  rw [diagQStep, pullbackStep_apply]
  exact (congrArg (diagStage m hm active (u+j)).symm H).trans
    (congrArg Additive.ofMul h.symm)


noncomputable abbrev diagQColimit := DirectLimit (diagQ (p := p) m hm active) (diagQStep (p := p) m hm active · · ·)

noncomputable def diagQColimitCyclic :
    diagQColimit (p := p) m hm active ≃+
      DirectLimit (fun n => ∀ i, C p (diagLength m active i n))
        (piStep (diagCycStep (p := p) m active) · · ·) := by
  exact pullbackDirectLimit (X := diagQ (p := p) m hm active) (piStep (diagCycStep (p := p) m active)) (diagStage (p := p) m hm active)

/-- A stopped coordinate has a finite cyclic limit; an unstopped one has
the standard Prüfer group as its limit. -/
abbrev diagonalLimitFactor (b : Bool) (r : ℕ) : Type :=
  bif b then ZMod (p^r) else Prufer p

noncomputable instance (b : Bool) (r : ℕ) :
    AddCommGroup (diagonalLimitFactor (p := p) b r) := by
  cases b
  · exact inferInstanceAs (AddCommGroup (Prufer p))
  · exact inferInstanceAs (AddCommGroup (ZMod (p^r)))

noncomputable def paper_diagonal_direct_limit :
    diagQColimit (p := p) m hm active ≃+
      (∀ i, diagonalLimitFactor (p := p) (active i) (m i-1)) := by
  refine (diagQColimitCyclic (p := p) m hm active).trans
    ((directLimitPi (diagCycStep (p := p) m active)).trans (AddEquiv.piCongrRight (fun i => ?_)))
  change system p (diagLength m active i) (diagLength_monotone m active i) ≃+
    diagonalLimitFactor (p := p) (active i) (m i-1)
  cases ha : active i with
  | true =>
    have h : diagLength m active i = fun n => min n (m i-1) := by
      funext n
      simp [diagLength,diagonalFactorLength,ha]
    exact (systemCongr p _ _ _ _ h).trans (finiteFactor p (m i-1))
  | false =>
    have h : diagLength m active i = id := by
      funext n
      simp [diagLength,diagonalFactorLength,ha]
    exact systemCongr p _ _ _ _ h

#print axioms diagQStep_is_shift
#print axioms paper_diagonal_direct_limit

end ArithmeticJet.LocalizedModel
