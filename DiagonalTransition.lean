import FullDiagonalCyclic

namespace ArithmeticJet.LocalizedModel
open ArithmeticJet.GroupTower
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

variable {σ : Type*} {p : ℕ} [Fact p.Prime]

noncomputable abbrev diagonalTower (m : σ → ℕ) (hm : ∀ i, 0 < m i)
    (active : σ → Bool) :=
  SolvesSubgroup σ p (diagonalLocal m hm active)

theorem diagonalTower_reflect (m : σ → ℕ) (hm : ∀ i, 0 < m i) (active : σ → Bool) :
    ∀ n (x : (K σ p)ˣ), x^p ∈ diagonalTower m hm active (n+1) ↔
      x ∈ diagonalTower m hm active n :=
  solvesSubgroup_reflect σ p _ (localizedLift_residue σ p _ _)

theorem diagonalStep_le_add (m : σ → ℕ) (active : σ → Bool) (n j : ℕ) (i : σ) :
    diagonalStep (n+j+1) m active i ≤ diagonalStep (n+1) m active i + j := by
  unfold diagonalStep
  split <;> omega

def scaleLabel (m : σ → ℕ) (active : σ → Bool) (n j : ℕ)
    (a : BoundedPowers (p := p) (n+1) m active) :
    BoundedPowers (p := p) (n+j+1) m active := by
  refine ⟨fun i => p^j * a.val i, ?_, ?_⟩
  · intro i
    simp only [Nat.add_sub_cancel, pow_add, mul_comm (p^j)]
    exact Nat.mul_lt_mul_of_pos_right (a.2.1 i) (pow_pos (Fact.out : p.Prime).pos _)
  · intro i
    have hd : p ^ diagonalStep (n+j+1) m active i ∣
        p ^ diagonalStep (n+1) m active i * p^j := by
      rw [← pow_add]
      exact pow_dvd_pow p (diagonalStep_le_add m active n j i)
    have ha : p ^ diagonalStep (n+1) m active i ∣ a.val i := a.2.2 i
    obtain ⟨z,hz⟩ := ha
    exact hd.trans ⟨z, by dsimp only; rw [hz]; ac_rfl⟩

theorem diagonal_shift_label [Fintype σ] (m : σ → ℕ) (hm : ∀ i, 0 < m i)
    (active : σ → Bool) (n j : ℕ) (a : BoundedPowers (p := p) (n+1) m active) :
    shift p (diagonalTower (p := p) m hm active) (diagonalTower_reflect m hm active) n j
      (boundedToQ (n+1) (by omega) m hm active a) =
    boundedToQ (n+j+1) (by omega) m hm active (scaleLabel m active n j a) := by
  classical
  unfold boundedToQ
  apply congrArg (fun x : diagonalTower (p := p) m hm active (n+j) => QuotientGroup.mk x)
  apply Subtype.ext
  change monomialUnit a.val ^ (p^j) = monomialUnit (fun i => p^j * a.val i)
  simp only [monomialUnit, ← Finset.prod_pow, ← pow_mul, mul_comm (p^j)]

#print axioms diagonal_shift_label

omit [Fact p.Prime] in
/-- The factor's digit transition is multiplication by p to the increment
of the factor length. For a stabilized factor this exponent is zero. -/
theorem diagonal_transition_factor (m : σ → ℕ) (hm : ∀ i, 0 < m i)
    (active : σ → Bool) (n j : ℕ) (i : σ) :
    p^j * p ^ diagonalStep (n+1) m active i =
      p ^ diagonalStep (n+j+1) m active i *
        p ^ (diagonalFactorLength (n+j+1) m active i - diagonalFactorLength (n+1) m active i) := by
  rw [← pow_add, ← pow_add]
  congr 1
  unfold diagonalFactorLength diagonalStep
  by_cases hi : active i = true
  · simp only [hi, if_true, Nat.add_sub_cancel]
    have := hm i
    omega
  · simp [hi]

#print axioms diagonal_transition_factor


theorem diagonal_length_monotone (m : σ → ℕ) (active : σ → Bool) (n j : ℕ) (i : σ) :
    diagonalFactorLength (n+1) m active i ≤ diagonalFactorLength (n+j+1) m active i := by
  unfold diagonalFactorLength
  split <;> omega

/-- The transition map on the canonical cyclic factors (natural representatives). -/
def diagonalDigitTransition (m : σ → ℕ) (active : σ → Bool) (n j : ℕ)
    (x : ∀ i, ZMod (p ^ diagonalFactorLength (n+1) m active i)) (i : σ) :
      ZMod (p ^ diagonalFactorLength (n+j+1) m active i) :=
  (p ^ (diagonalFactorLength (n+j+1) m active i - diagonalFactorLength (n+1) m active i) *
      (x i).val : ℕ)

theorem diagonalDigitTransition_val (m : σ → ℕ) (active : σ → Bool) (n j : ℕ)
    (x : ∀ i, ZMod (p ^ diagonalFactorLength (n+1) m active i)) (i : σ) :
    (diagonalDigitTransition m active n j x i).val =
      p ^ (diagonalFactorLength (n+j+1) m active i - diagonalFactorLength (n+1) m active i) *
        (x i).val := by
  unfold diagonalDigitTransition
  apply ZMod.val_natCast_of_lt
  haveI : NeZero (p ^ diagonalFactorLength (n+1) m active i) :=
    ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (x i))
    (pow_pos (Fact.out : p.Prime).pos
      (diagonalFactorLength (n+j+1) m active i - diagonalFactorLength (n+1) m active i))
  rwa [← pow_add, Nat.sub_add_cancel (diagonal_length_monotone m active n j i)] at h

private theorem cyclic_symm_label [Fintype σ] (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i)
    (active : σ → Bool) (k : ℕ) (hk : 0 < k)
    (x : ∀ i, ZMod (p ^ diagonalFactorLength k m active i)) :
    ∃ a : BoundedPowers (p := p) k m active,
      (paper_diagonal_cyclic_equiv k hk m hm active).symm (Multiplicative.ofAdd x) =
         boundedToQ k hk m (fun i => by have := hm i; omega) active a ∧
      ∀ i, a.val i = p ^ diagonalStep k m active i * (x i).val := by
  let hpos (i : σ) : 0 < m i := by have := hm i; omega
  let y (i : σ) := ZMod.ringEquivCongr (cyclicLength_eq (p := p) k m hpos active i).symm (x i)
  let a := diagonalDigits k m active hpos y
  refine ⟨a, ?_, fun i => ?_⟩
  · change boundedToQ k hk m hpos active (diagonalDigits k m active hpos
      (fun i => (ZMod.ringEquivCongr (cyclicLength_eq (p := p) k m hpos active i)).symm (x i))) = _
    congr 1
    apply congrArg (diagonalDigits k m active hpos)
    funext i
    exact congrArg (fun E : ZMod _ ≃+* ZMod _ => E (x i)) (ZMod.ringEquivCongr_symm _)
  · change p ^ diagonalStep k m active i * (y i).val = _
    congr 1
    dsimp [y]
    exact ZMod.ringEquivCongr_val _ _

theorem paper_diagonal_cyclic_transition [Fintype σ]
    (m : σ → ℕ) (hm : ∀ i, 2 ≤ m i) (active : σ → Bool) (n j : ℕ)
    (x : ∀ i, ZMod (p ^ diagonalFactorLength (n+1) m active i)) :
    shift p (diagonalTower (p := p) m (fun i => by have := hm i; omega) active)
      (diagonalTower_reflect m (fun i => by have := hm i; omega) active) n j
      ((paper_diagonal_cyclic_equiv (n+1) (by omega) m hm active).symm (Multiplicative.ofAdd x)) =
    (paper_diagonal_cyclic_equiv (n+j+1) (by omega) m hm active).symm
      (Multiplicative.ofAdd (diagonalDigitTransition m active n j x)) := by
  obtain ⟨a,ha,hea⟩ := cyclic_symm_label m hm active (n+1) (by omega) x
  obtain ⟨b,hb,heb⟩ := cyclic_symm_label m hm active (n+j+1) (by omega)
    (diagonalDigitTransition m active n j x)
  rw [ha,hb,diagonal_shift_label]
  congr 1
  apply Subtype.ext
  funext i
  change p^j * a.val i = b.val i
  rw [hea,heb,diagonalDigitTransition_val, ← mul_assoc, diagonal_transition_factor m
    (fun i => by have := hm i; omega) active n j i, mul_assoc]

#print axioms paper_diagonal_cyclic_transition

end ArithmeticJet.LocalizedModel
