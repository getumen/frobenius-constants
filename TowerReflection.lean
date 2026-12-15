
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.Tactic.Ring

namespace ArithmeticJet.Reflection
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K]
variable {p : ℕ} (hp : p.Prime) (hn : (p:R) ≠ 0)
variable (rho : R →+* K) (phi : R →+* R)
variable (surj : Function.Surjective rho)
variable (ker : ∀ x, rho x = 0 ↔ (p:R) ∣ x)
variable (fro : ∀ x, rho (phi x) = rho x ^ p)

def Sol (p : ℕ) (rho : R →+* K) (phi : R →+* R) (k : ℕ) (g : K) : Prop :=
  ∃ F, rho F = g ∧ (p:R)^k ∣ phi F - F^p

include hp in
omit [IsDomain R] in
theorem gain {a b : R} (j : ℕ) (h : (p:R)^(j+1) ∣ a-b) :
    (p:R)^(j+2) ∣ a^p-b^p := by
  obtain ⟨c, hc⟩ := h
  have hab : a = (p:R)^(j+1)*c+b := by rw [← hc]; ring
  rw [hab]
  apply Nat.Prime.dvd_add_pow_sub_pow_of_dvd _ _ hp
  · rw [mul_pow, ← pow_mul]
    have hj : j+2 ≤ (j+1)*p :=
      le_trans (by omega : j+2 ≤ (j+1)*2) (Nat.mul_le_mul_left _ hp.two_le)
    exact (pow_dvd_pow (p:R) hj).mul_right _
  · refine ⟨c, ?_⟩
    rw [show j+2 = j+1+1 by omega, pow_succ (p:R) (j+1)]
    ring

include hp hn ker fro in
theorem uniqueness {a b : R} (k : ℕ)
    (ha : (p:R)^(k+1) ∣ phi a-a^p) (hb : (p:R)^(k+1) ∣ phi b-b^p)
    (hr : rho a = rho b) : (p:R)^(k+1) ∣ a-b := by
  induction k with
  | zero => simpa using (ker (a-b)).1 (by simp [hr])
  | succ k ih =>
    have hm : (p:R)^(k+1) ∣ (p:R)^(k+2) := pow_dvd_pow _ (by omega)
    obtain ⟨E,hE⟩ := ih (hm.trans ha) (hm.trans hb)
    have hg := gain hp k (show (p:R)^(k+1) ∣ a-b from ⟨E,hE⟩)
    have hf : (p:R)^(k+2) ∣ phi (a-b) := by
      rw [map_sub, show phi a - phi b =
        (phi a-a^p) + (a^p-b^p) - (phi b-b^p) by ring]
      exact (ha.add hg).sub hb
    rw [hE, map_mul, map_pow, map_natCast, show k+2=k+1+1 by omega, pow_succ] at hf
    have hpE := (mul_dvd_mul_iff_left (pow_ne_zero (k+1) hn)).1 hf
    have hzero : rho (phi E) = 0 := (ker _).2 hpE
    rw [fro, pow_eq_zero_iff hp.ne_zero] at hzero
    rw [hE, show k+1+1=k+2 by omega, pow_succ]
    exact mul_dvd_mul_left _ ((ker E).1 hzero)

include hp hn surj ker fro in
theorem correction [CharP K p] (k : ℕ) (U D : R)
    (hD : phi U-U^p=(p:R)^(k+1)*D) :
    Sol p rho phi (k+2) (rho U) ↔ ∃ z : K, z^p = rho D := by
  have hzero : rho (p:R) = 0 := (ker _).2 dvd_rfl
  have aux (G : R) :
      ((p:R)^(k+2) ∣ phi (U+(p:R)^(k+1)*G)-(U+(p:R)^(k+1)*G)^p) ↔
        rho D + rho G^p = 0 := by
    have hh : (p:R)^(k+1) ∣ (U+(p:R)^(k+1)*G)-U := ⟨G, by ring⟩
    have hd := gain hp k hh
    have hpart : phi (U+(p:R)^(k+1)*G)-(U+(p:R)^(k+1)*G)^p =
        (p:R)^(k+1)*(D+phi G)-((U+(p:R)^(k+1)*G)^p-U^p) := by
      rw [map_add,map_mul,map_pow,map_natCast]
      have he : phi U=(p:R)^(k+1)*D+U^p := by rw [← hD]; ring
      rw [he]; ring
    rw [hpart, dvd_sub_left hd, show k+2=k+1+1 by omega, pow_succ (p:R) (k+1),
      mul_dvd_mul_iff_left (pow_ne_zero _ hn), ← ker, map_add, fro]
  have sh : ∀ z : K, (-z)^p = -(z^p) := by
    letI : Fact p.Prime := ⟨hp⟩
    intro z
    exact (frobenius K p).map_neg z
  constructor
  · rintro ⟨F,hF,hsol⟩
    have hm : (p:R)^(k+1) ∣ (p:R)^(k+2) := pow_dvd_pow _ (by omega)
    obtain ⟨G,hG⟩ := uniqueness hp hn rho phi ker fro k (hm.trans hsol) ⟨D,hD⟩ hF
    have hEq : F=U+(p:R)^(k+1)*G := by rw [← hG]; ring
    rw [hEq] at hsol
    have he := (aux G).1 hsol
    exact ⟨-rho G, by rw [sh]; exact (eq_neg_of_add_eq_zero_left he).symm⟩
  · rintro ⟨z,hz⟩
    obtain ⟨G,hG⟩ := surj (-z)
    refine ⟨U+(p:R)^(k+1)*G, by simp [hzero], (aux G).2 ?_⟩
    rw [hG,sh,hz,add_neg_cancel]



include hp ker in
omit [IsDomain R] in
theorem normalized_power (j : ℕ) (hj : 0 < j) (B E : R) :
    ∃ D : R, (B + (p:R)^j*E)^p-B^p=(p:R)^(j+1)*D ∧
      rho D = rho B^(p-1)*rho E + (if p=2 ∧ j=1 then rho E^2 else 0) := by
  classical
  let X : R := (p:R)^j*E
  let f (i : ℕ) := X^(i-1)*B^(p-i-1)*(((p.choose i)/p : ℕ) : R)
  let S : R := ∑ i ∈ Finset.Ioo 0 p, f i
  have hzero : rho (p:R)=0 := (ker _).2 dvd_rfl
  have hX : rho X = 0 := by simp [X,hzero,zero_pow hj.ne']
  have hS : rho S = rho B^(p-2) := by
    unfold S
    rw [map_sum, Finset.sum_eq_single 1]
    · simp [f, Nat.choose_one_right, Nat.div_self hp.pos, show p-1-1 = p-2 by omega]
    · intro i hi hne
      have hi0 := (Finset.mem_Ioo.1 hi).1
      have hi1 : i-1 ≠ 0 := by omega
      simp [f, hX, zero_pow hi1]
    · intro hbad
      exact (hbad (Finset.mem_Ioo.2 ⟨by decide, hp.one_lt⟩)).elim
  have hprod : j+1 ≤ j*p :=
    le_trans (by omega : j+1 ≤ j*2) (Nat.mul_le_mul_left _ hp.two_le)
  let t := j*p-(j+1)
  let D : R := E*B*S+(p:R)^t*E^p
  have hpow : X^p = (p:R)^(j+1)*((p:R)^t*E^p) := by
    rw [show X^p = (p:R)^(j*p)*E^p by simp [X,mul_pow,pow_mul],
      ← mul_assoc, ← pow_add, show j+1+t = j*p by dsimp [t]; omega]
  refine ⟨D, ?_, ?_⟩
  · change (B+X)^p-B^p=(p:R)^(j+1)*D
    have hs :
        (∑ i ∈ Finset.Ioo 0 p, X^i*B^(p-i)*(((p.choose i)/p : ℕ) : R)) = X*B*S := by
      unfold S
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hi0, hip⟩ := Finset.mem_Ioo.1 hi
      have h1 : X^i = X^(i-1)*X := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ i)]
      have h2 : B^(p-i) = B^(p-i-1)*B := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p-i)]
      rw [h1,h2]
      simp only [f]
      ring
    rw [add_comm B X, (Commute.all X B).add_pow_prime_eq hp, hs, hpow]
    unfold D X
    rw [pow_succ (p:R) j]
    ring
  · have hhead : rho E * rho B * rho B^(p-2) = rho B^(p-1)*rho E := by
      rw [show p-1 = p-2+1 by have := hp.two_le; omega, pow_succ]
      ring
    have hlast : rho ((p:R)^t*E^p) = (if p=2 ∧ j=1 then rho E^2 else 0) := by
      by_cases h : p=2 ∧ j=1
      · obtain ⟨rfl,rfl⟩ := h
        norm_num [t]
      · have ht : 0 < t := by
          by_cases h' : j=1
          · have hp3 : 3 ≤ p := by have := hp.two_le; omega
            dsimp [t]
            rw [h', one_mul]
            omega
          · have hj2 : 2 ≤ j := by omega
            have hm := Nat.mul_le_mul_left j hp.two_le
            dsimp [t]
            omega
        simp [map_mul,map_pow,hzero,zero_pow ht.ne',h]
    change rho (E*B*S + (p:R)^t*E^p) = _
    rw [map_add, map_mul, map_mul, hS, hhead, hlast]


include hp in
omit [IsDomain R] in
theorem power_up (k : ℕ) (g : K) (h : Sol p rho phi (k+1) g) :
    Sol p rho phi (k+2) (g^p) := by
  obtain ⟨G, hr, hs⟩ := h
  exact ⟨G^p, by rw [map_pow,hr], by rw [map_pow]; exact gain hp k hs⟩

include hp hn surj ker fro in
/-- Power reflection for a Frobenius lift with residue field. Level one is n = 0. -/
theorem power_reflection [CharP K p] (n : ℕ) (g : K) (hgn : g ≠ 0) :
    Sol p rho phi (n+2) (g^p) ↔ Sol p rho phi (n+1) g := by
  letI : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero =>
    have hbase : Sol p rho phi (0+1) g := by
      obtain ⟨G,hG⟩ := surj g
      exact ⟨G,hG,by simpa using (ker (phi G-G^p)).1 (by simp [fro])⟩
    exact ⟨fun _ => hbase, power_up hp rho phi 0 g⟩
  | succ n ih =>
    refine ⟨?_,power_up hp rho phi _ g⟩
    intro hs
    have hw : Sol p rho phi (n+2) (g^p) := by
      obtain ⟨W,hW,hWp⟩ := hs
      exact ⟨W,hW,(pow_dvd_pow (p:R) (by omega : n+2≤n+1+2)).trans hWp⟩
    obtain ⟨G,hG,hGp⟩ := ih.mp hw
    obtain ⟨E,hE⟩ := hGp
    obtain ⟨D,hD,hDred⟩ := normalized_power hp rho ker (n+1) (by omega) (G^p) E
    have hGD : phi (G^p) - (G^p)^p = (p:R)^(n+1+1)*D := by
      rw [map_pow, show phi G=G^p+(p:R)^(n+1)*E by rw [← hE]; ring]
      exact hD
    have hss : Sol p rho phi (n+1+2) (rho (G^p)) := by simpa [hG] using hs
    obtain ⟨z,hz⟩ := (correction hp hn rho phi surj ker fro (n+1) (G^p) D hGD).1 hss
    let w := if p=2 ∧ n+1=1 then rho E else 0
    have hpw : w^p = (if p=2 ∧ n+1=1 then rho E^2 else 0) := by
      by_cases h : p=2 ∧ n+1=1
      · simp [w,h]
      · rw [show w=0 by exact if_neg h, zero_pow hp.ne_zero, if_neg h]
    let a := g^(p-1)
    have ha : a ≠ 0 := pow_ne_zero _ hgn
    have hres : z^p = a^p*rho E+w^p := by
      rw [hz,hDred,map_pow,hG,← hpw]
      congr 1
      simp only [a, ← pow_mul]
      rw [Nat.mul_comm p (p-1)]
    have hroot : ∃ v : K, v^p = rho E := by
      refine ⟨(z-w)/a,?_⟩
      have hsub : (z-w)^p=z^p-w^p := (frobenius K p).map_sub z w
      rw [div_pow,hsub,hres,add_sub_cancel_right,mul_comm (a^p),mul_div_cancel_right₀ _ (pow_ne_zero _ ha)]
    have he := (correction hp hn rho phi surj ker fro n G E hE).2 hroot
    simpa [hG] using he

#print axioms power_reflection


include hp hn surj ker fro in
theorem power_reflection_iterate [CharP K p] (n j : ℕ) (g : K) (hgn : g ≠ 0) :
    Sol p rho phi (n+j+1) (g^(p^j)) ↔ Sol p rho phi (n+1) g := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ p j, pow_mul]
    exact (power_reflection hp hn rho phi surj ker fro (n+j) _
      (pow_ne_zero _ hgn)).trans ih

#print axioms power_reflection_iterate

end ArithmeticJet.Reflection
