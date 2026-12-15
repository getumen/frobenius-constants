import DiagonalQuotientUnique

namespace ArithmeticJet.LocalizedModel
open ArithmeticJet.GroupTower

variable {σ : Type*} {p : ℕ} [Fact p.Prime]
variable (k : ℕ) (m : σ → ℕ) (active : σ → Bool)

def diagonalStep (i : σ) : ℕ := if active i then k - m i else 0

abbrev diagonalCyclicOrder (i : σ) : ℕ := p ^ ((k-1) - diagonalStep k m active i)

private theorem diagonalStep_le (hm : ∀ i, 0 < m i) (i : σ) :
    diagonalStep k m active i ≤ k-1 := by
  unfold diagonalStep
  split
  · have := hm i; omega
  · omega

omit [Fact p.Prime] in
theorem diagonalCyclicOrder_mul (hm : ∀ i, 0 < m i) (i : σ) :
    p ^ diagonalStep k m active i * diagonalCyclicOrder (p := p) k m active i = p ^ (k-1) := by
  rw [← pow_add, Nat.add_sub_of_le (diagonalStep_le k m active hm i)]

private instance cyclic_neZero (i : σ) : NeZero (diagonalCyclicOrder (p := p) k m active i) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- Interpreting a cyclic digit as the bounded monomial exponent it labels. -/
noncomputable def diagonalDigits (hm : ∀ i, 0 < m i) :
    (∀ i, ZMod (diagonalCyclicOrder (p := p) k m active i)) ≃
      BoundedPowers (p := p) k m active where
  toFun x := ⟨fun i => p ^ diagonalStep k m active i * (x i).val, by
    constructor
    · intro i
      rw [← diagonalCyclicOrder_mul (p := p) k m active hm i]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pow_pos (Fact.out : p.Prime).pos _)
    · intro i
      exact dvd_mul_right _ _⟩
  invFun a i := (a.val i / p ^ diagonalStep k m active i : ℕ)
  left_inv x := by
    funext i
    change (((p ^ diagonalStep k m active i * (x i).val) /
      p ^ diagonalStep k m active i : ℕ) : ZMod _) = x i
    rw [Nat.mul_div_cancel_left _ (pow_pos (Fact.out : p.Prime).pos _)]
    exact ZMod.natCast_zmod_val _
  right_inv a := by
    apply Subtype.ext
    funext i
    have hh : (a.val i : ℕ) < p ^ (k-1) := a.2.1 i
    have hh' := lt_of_lt_of_le hh (diagonalCyclicOrder_mul (p := p) k m active hm i).ge
    change p ^ diagonalStep k m active i *
      ((a.val i / p ^ diagonalStep k m active i : ℕ) : ZMod (diagonalCyclicOrder (p := p) k m active i)).val = a.val i
    rw [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hh')),
      Nat.mul_comm]
    exact Nat.div_mul_cancel (a.2.2 i)

#print axioms diagonalDigits


private theorem monomialUnit_add [Fintype σ] (a b : σ → ℕ) :
    monomialUnit (p := p) (fun i => a i + b i) = monomialUnit a * monomialUnit b := by
  simp only [monomialUnit, pow_add, Finset.prod_mul_distrib]

private theorem monomialUnit_mul_exponent [Fintype σ] (q : ℕ) (a : σ → ℕ) :
    monomialUnit (p := p) (fun i => q * a i) = monomialUnit a ^ q := by
  rw [monomialUnit, monomialUnit, ← Finset.prod_pow]
  simp only [← pow_mul, Nat.mul_comm q]

theorem diagonalDigits_add_label [Fintype σ]
    (hk : 0 < k) (hm : ∀ i, 0 < m i)
    (x y : ∀ i, ZMod (diagonalCyclicOrder (p := p) k m active i)) :
    boundedToQ k hk m hm active (diagonalDigits k m active hm (x+y)) =
    boundedToQ k hk m hm active (diagonalDigits k m active hm x) *
    boundedToQ k hk m hm active (diagonalDigits k m active hm y) := by
  classical
  let a := diagonalDigits k m active hm x
  let b := diagonalDigits k m active hm y
  let c := diagonalDigits k m active hm (x+y)
  let e (i : σ) := ((x i).val + (y i).val) / diagonalCyclicOrder (p := p) k m active i
  let q := p ^ (k-1)
  have hh : (fun i => c.val i + q * e i) = (fun i => a.val i + b.val i) := by
    funext i
    change p ^ diagonalStep k m active i * (x i + y i).val + q * e i =
      p ^ diagonalStep k m active i * (x i).val +
      p ^ diagonalStep k m active i * (y i).val
    have hqi : p ^ diagonalStep k m active i * diagonalCyclicOrder (p := p) k m active i = q :=
      diagonalCyclicOrder_mul k m active hm i
    rw [ZMod.val_add, ← hqi]
    dsimp only [e]
    rw [Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div, Nat.mul_add]
  change boundedToQ k hk m hm active c =
    boundedToQ k hk m hm active a * boundedToQ k hk m hm active b
  unfold boundedToQ
  rw [← QuotientGroup.mk_mul]
  apply QuotientGroup.eq.mpr
  change ∃ z : (K σ p)ˣ, z ^ q =
    (monomialUnit c.val)⁻¹ * (monomialUnit a.val * monomialUnit b.val)
  refine ⟨monomialUnit e, ?_⟩
  have he := congrArg (monomialUnit (p := p) (σ := σ)) hh
  rw [monomialUnit_add, monomialUnit_add, monomialUnit_mul_exponent] at he
  rw [← he, inv_mul_cancel_left]

/-- The solution quotient is a product of cyclic groups with the prescribed lengths,
with the forward map sending digits to their coordinate monomial classes. -/
noncomputable def diagonalCyclicEquiv [Fintype σ]
    (hk : 0 < k) (hm : ∀ i, 0 < m i)
    (hclass : ∀ g : (K σ p)ˣ,
       SolvesAt σ p (diagonalLocal m hm active) k (g : K σ p) →
         BoundedDiagonalForm k m active (g : K σ p)) :
    Multiplicative (∀ i, ZMod (diagonalCyclicOrder (p := p) k m active i)) ≃*
      Q p (SolvesSubgroup σ p (diagonalLocal m hm active)) (k-1) where
  toEquiv := (Multiplicative.toAdd (α := ∀ i, ZMod (diagonalCyclicOrder (p := p) k m active i))).trans
    ((diagonalDigits k m active hm).trans (diagonalQuotientLabels k hk m hm active hclass))
  map_mul' := diagonalDigits_add_label k m active hk hm

#print axioms diagonalCyclicEquiv

end ArithmeticJet.LocalizedModel
