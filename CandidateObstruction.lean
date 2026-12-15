import DiagonalObstruction

namespace ArithmeticJet.Diagonal

variable {R K I : Type*} [CommRing R] [IsDomain R] [Field K] [Fintype I]
variable {p : ℕ} [CharP K p]

/-- Pull the p-th power of a unit out of an additive perturbation. -/
theorem normalize_unit_factor {A : Type*} [CommRing A] {p : ℕ}
    (u : Aˣ) (c d : A) :
    (u : A)^p + c*d = (u : A)^p * (1+c*(d*(((u^p)⁻¹ : Aˣ) : A))) := by
  have hu : (u : A)^p * (((u^p)⁻¹ : Aˣ) : A) = 1 := by
    rw [← Units.val_pow_eq_pow_val]
    exact Units.mul_inv _
  calc
    _ = (u : A)^p + c*d*((u : A)^p * (((u^p)⁻¹ : Aˣ) : A)) := by rw [hu, mul_one]
    _ = _ := by ring

/-- Connect the normalized diagonal expansion with the residue obstruction
for the actual candidate representing a previously surviving residue. -/
theorem candidate_obstruction
    (hp : p.Prime) (hn : (p : R) ≠ 0)
    (rho : R →+* K) (Phi : R →+* R)
    (hsurj : Function.Surjective rho) (hker : ∀ x, rho x = 0 ↔ (p : R) ∣ x)
    (hfro : ∀ x, rho (Phi x) = rho x ^ p)
    (k : ℕ) (hk : 2 ≤ k) (m t b : I → ℕ)
    (hm : ∀ i, 2 ≤ m i) (hprec : ∀ i, k ≤ m i + t i)
    (x E : I → R) (H W : R)
    (hx : ∀ i, Phi (x i) = x i ^ p * (1 + (p : R) ^ (m i) * E i))
    (hH : Phi H = H ^ p * (1 + (p : R) * W))
    (F : R) (hF : F = (∏ i, x i ^ (p ^ (t i) * b i)) * H ^ (p ^ (k-1)))
    (hFu : rho F ≠ 0) :
    ArithmeticJet.Reflection.Sol p rho Phi (k+1) (rho F) ↔
      ∃ z : K, z^p =
        (∑ i, if m i + t i = k then (b i : K) * rho (E i) else 0) +
          rho W + (if p = 2 then rho W ^ 2 else 0) := by
  obtain ⟨D,hD,hDr⟩ := normalized_diagonal_defect hp rho hker k hk m t b hm hprec E W
  have hex : Phi F = F ^ p * (1 + (p : R) ^ k * D) := by
    rw [← hD, hF]
    simp only [map_mul, map_prod, map_pow, hx, hH, mul_pow]
    rw [Finset.prod_mul_distrib]
    have auxiliary : (∏ i, (x i ^ p) ^ (p ^ t i * b i)) =
        (∏ i, x i ^ (p ^ t i * b i)) ^ p := by
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      rw [← pow_mul, ← pow_mul, Nat.mul_comm p]
    rw [auxiliary, ← pow_mul, ← pow_mul, Nat.mul_comm p (p^(k-1))]
    ring
  have hdelta : Phi F - F ^ p = (p : R) ^ ((k-1)+1) * (F ^ p * D) := by
    rw [hex, show k - 1 + 1 = k by omega]
    ring
  have hc := ArithmeticJet.Reflection.correction hp hn rho Phi hsurj hker hfro
    (k-1) F (F^p*D) hdelta
  rw [show k-1+2=k+1 by omega] at hc
  rw [hc, map_mul, map_pow, hDr]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z / rho F, ?_⟩
    rw [div_pow,hz,mul_comm (rho F^p),mul_div_cancel_right₀ _ (pow_ne_zero _ hFu)]
  · rintro ⟨z,hz⟩
    exact ⟨rho F * z, by rw [mul_pow,hz]⟩

#print axioms candidate_obstruction

end ArithmeticJet.Diagonal
