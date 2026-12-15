
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! Pure group theory for power-reflecting towers. Index n is level k=n+1. -/
namespace ArithmeticJet.GroupTower
variable {G : Type*} [CommGroup G] (p : ℕ) (S : ℕ → Subgroup G)

def Powers (n : ℕ) : Subgroup G := (powMonoidHom (p^n) : G →* G).range

def Denom (n : ℕ) : Subgroup (S n) := (Powers (G:=G) p n).comap (S n).subtype

abbrev Q (n : ℕ) := S n ⧸ Denom p S n

def FirstDenom (n : ℕ) : Subgroup (S n) := (Powers (G:=G) p 1).comap (S n).subtype

abbrev V (n : ℕ) := S n ⧸ FirstDenom p S n

variable (reflect : ∀ (n : ℕ) (x : G), x^p ∈ S (n+1) ↔ x ∈ S n)
variable (inj : Function.Injective (fun x : G => x^p))

include reflect in
theorem reflect_iter (n j : ℕ) (x : G) : x^(p^j) ∈ S (n+j) ↔ x ∈ S n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ p j, pow_mul]
    exact (reflect (n+j) (x^(p^j))).trans ih

include inj in
theorem pow_injective_iter (j : ℕ) : Function.Injective (fun x : G => x^(p^j)) := by
  induction j with
  | zero => simpa using (Function.injective_id (α:=G))
  | succ j ih =>
    intro x y h
    simp only [pow_succ p j,pow_mul] at h
    exact ih (inj h)

private def shiftRep (n j : ℕ) : S n →* S (n+j) where
  toFun := fun x => ⟨(x:G)^(p^j), (reflect_iter p S reflect n j x).2 x.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [mul_pow]

def shift (n j : ℕ) : Q p S n →* Q p S (n+j) :=
  QuotientGroup.map _ _ (shiftRep p S reflect n j) (by
    rintro ⟨x,hx⟩ ⟨g,hg⟩
    change ∃ z : G, z^(p^(n+j)) = x^(p^j)
    change g^(p^n) = x at hg
    exact ⟨g, by rw [pow_add,pow_mul, ← hg]⟩)

def lower (n : ℕ) : Q p S (n+1) →* V p S (n+1) :=
  QuotientGroup.map _ _ (MonoidHom.id _) (by
    rintro ⟨x,hx⟩ ⟨g,hg⟩
    change ∃ z : G, z^(p^1) = x
    change g^(p^(n+1)) = x at hg
    exact ⟨g^(p^n), by rw [pow_succ p n, pow_mul] at hg; simpa using hg⟩)

theorem lower_surjective (n : ℕ) : Function.Surjective (lower p S n) := by
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨QuotientGroup.mk x, rfl⟩

include inj in
theorem shift_injective (n j : ℕ) : Function.Injective (shift p S reflect n j) := by
  apply (injective_iff_map_eq_one _).2
  intro x hx
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  have hh : (QuotientGroup.mk (shiftRep p S reflect n j a) : Q p S (n+j)) = 1 := hx
  obtain ⟨g,hg⟩ := (QuotientGroup.eq_one_iff _).1 hh
  have he : g^(p^(n+j)) = (a:G)^(p^j) := hg
  rw [pow_add,pow_mul] at he
  exact (QuotientGroup.eq_one_iff _).2 ⟨g,pow_injective_iter p inj j he⟩

theorem exact_one (n : ℕ) (x : Q p S (n+1)) :
    (∃ y, shift p S reflect n 1 y = x) ↔ lower p S n x = 1 := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
    have hb : lower p S n (shift p S reflect n 1 (QuotientGroup.mk b)) = 1 := by
      exact (QuotientGroup.eq_one_iff _).2 ⟨(b:G),rfl⟩
    rwa [hy] at hb
  · intro h
    have ha : (QuotientGroup.mk a : V p S (n+1)) = 1 := h
    obtain ⟨g,hg⟩ := (QuotientGroup.eq_one_iff _).1 ha
    have he : g^p = (a:G) := by simpa using hg
    let b : S n := ⟨g,(reflect n g).1 (he ▸ a.2)⟩
    refine ⟨QuotientGroup.mk b,?_⟩
    have hh : shiftRep p S reflect n 1 b = a := Subtype.ext (by simpa [shiftRep,b] using he)
    exact congrArg QuotientGroup.mk hh

#print axioms shift_injective
#print axioms exact_one
#print axioms lower_surjective



theorem exact_range (n : ℕ) : (shift p S reflect n 1).range = (lower p S n).ker := by
  ext x
  exact exact_one p S reflect n x

include inj in
theorem torsion_range (n j : ℕ) (x : Q p S (n+j)) :
    (∃ y, shift p S reflect n j y = x) ↔ x^(p^n) = 1 := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
    rw [← hy]
    suffices (QuotientGroup.mk ((shiftRep p S reflect n j b)^(p^n)) :
      Q p S (n+j)) = 1 by exact this
    apply (QuotientGroup.eq_one_iff _).2
    refine ⟨(b:G),?_⟩
    change (b:G)^(p^(n+j)) = ((b:G)^(p^j))^(p^n)
    rw [Nat.add_comm n j,pow_add,pow_mul]
  · intro h
    have hq : (QuotientGroup.mk (a^(p^n)) : Q p S (n+j)) = 1 := h
    obtain ⟨g,hg⟩ := (QuotientGroup.eq_one_iff _).1 hq
    change g^(p^(n+j)) = (a:G)^(p^n) at hg
    conv at hg => lhs; rw [Nat.add_comm n j,pow_add,pow_mul]
    have hh : g^(p^j) = (a:G) := pow_injective_iter p inj n hg
    let b : S n := ⟨g,(reflect_iter p S reflect n j g).1 (hh ▸ a.2)⟩
    refine ⟨QuotientGroup.mk b,?_⟩
    have he : shiftRep p S reflect n j b = a := Subtype.ext hh
    exact congrArg QuotientGroup.mk he

#print axioms exact_range
#print axioms torsion_range


abbrev Torsion (n j : ℕ) : Subgroup (Q p S (n+j)) :=
  (powMonoidHom (p^n)).ker

include inj in
noncomputable def torsionEquiv (n j : ℕ) :
    Q p S n ≃* Torsion p S n j := by
  let f := (shift p S reflect n j).codRestrict (Torsion p S n j)
    (fun x => (torsion_range p S reflect inj n j _).1 ⟨x,rfl⟩)
  apply MulEquiv.ofBijective f
  refine ⟨?_,?_⟩
  · intro x y h
    exact shift_injective p S reflect inj n j (congrArg Subtype.val h)
  · intro y
    obtain ⟨x,hx⟩ := (torsion_range p S reflect inj n j y.val).2 y.2
    exact ⟨x,Subtype.ext hx⟩

/-- Identify the first-layer quotient with the image of S n in G/G^p. -/
def firstLayerEmbedding (n : ℕ) : V p S n →* G ⧸ Powers (G:=G) p 1 :=
  QuotientGroup.map _ _ (S n).subtype le_rfl

theorem firstLayerEmbedding_injective (n : ℕ) :
    Function.Injective (firstLayerEmbedding p S n) := by
  apply (injective_iff_map_eq_one _).2
  intro x hx
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  have h : (QuotientGroup.mk a.val : G ⧸ Powers (G:=G) p 1) = 1 := hx
  exact (QuotientGroup.eq_one_iff a).2 ((QuotientGroup.eq_one_iff a.val).1 h)

#print axioms torsionEquiv
#print axioms firstLayerEmbedding_injective


include inj in
include reflect in
theorem cardinal_succ (n : ℕ) :
    Nat.card (Q p S (n+1)) = Nat.card (V p S (n+1)) * Nat.card (Q p S n) := by
  let f := lower p S n
  let e := QuotientGroup.quotientKerEquivOfSurjective f (lower_surjective p S n)
  have hk : Nat.card f.ker = Nat.card (Q p S n) := by
    rw [show f.ker = (shift p S reflect n 1).range from (exact_range p S reflect n).symm]
    exact Nat.card_congr (MonoidHom.ofInjective (shift_injective p S reflect inj n 1)).symm.toEquiv
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker, Nat.card_congr e.toEquiv, hk]

#print axioms cardinal_succ

end ArithmeticJet.GroupTower
