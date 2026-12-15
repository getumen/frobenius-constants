import DiagonalQuotient

namespace ArithmeticJet.LocalizedModel

variable {σ : Type*} {p : ℕ} [Fact p.Prime]

def diagonalFactorLength (k : ℕ) (m : σ → ℕ) (active : σ → Bool) (i : σ) : ℕ :=
  if active i then min (k-1) (m i-1) else k-1

omit [Fact p.Prime] in
theorem diagonal_factor_product (k : ℕ) (hk : 0 < k)
    (m : σ → ℕ) (hm : ∀ i, 0 < m i) (active : σ → Bool) (i : σ) :
    p ^ (if active i then k - m i else 0) * p ^ diagonalFactorLength k m active i =
      p ^ (k-1) := by
  rw [← pow_add]
  congr 1
  unfold diagonalFactorLength
  by_cases h : active i = true
  · simp only [h, if_true]
    have hh := hm i
    omega
  · simp [h]

/-- Allowed bounded exponents are in bijection with the finite cyclic digits. -/
noncomputable def boundedDigits (k : ℕ) (hk : 0 < k) (m : σ → ℕ)
    (hm : ∀ i, 0 < m i) (active : σ → Bool) :
    BoundedPowers (p := p) k m active ≃
      (∀ i, Fin (p ^ diagonalFactorLength k m active i)) := by
  let d (i : σ) := p ^ (if active i then k - m i else 0)
  let L (i : σ) := p ^ diagonalFactorLength k m active i
  have hd (i : σ) : 0 < d i := pow_pos (Fact.out : p.Prime).pos _
  have hmul (i : σ) : d i * L i = p ^ (k-1) := diagonal_factor_product k hk m hm active i
  refine {
    toFun := fun a i => ⟨a.val i / d i, (Nat.div_lt_iff_lt_mul (hd i)).mpr ?_⟩
    invFun := fun b => ⟨fun i => d i * (b i : ℕ), ?_, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · rw [Nat.mul_comm,hmul]
    exact a.2.1 i
  · intro i
    rw [← hmul]
    exact Nat.mul_lt_mul_of_pos_left (b i).isLt (hd i)
  · intro i
    exact dvd_mul_right (d i) (b i : ℕ)
  · intro a
    apply Subtype.ext
    funext i
    change d i * (a.val i / d i) = a.val i
    rw [Nat.mul_comm,Nat.div_mul_cancel (a.2.2 i)]
  · intro b
    funext i
    apply Fin.ext
    exact Nat.mul_div_cancel_left (b i) (hd i)

#print axioms boundedDigits

end ArithmeticJet.LocalizedModel
