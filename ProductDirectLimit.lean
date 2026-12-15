import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Data.Finset.Lattice.Fold

namespace ArithmeticJet

section
variable {I : Type*} [Fintype I] {G : I → ℕ → Type*}
variable [∀ i n, AddCommGroup (G i n)]
variable (f : ∀ i u v, u ≤ v → G i u →+ G i v)
variable [∀ i, DirectedSystem (G i) (f i · · ·)]

def piStep (u v : ℕ) (h : u ≤ v) : (∀ i, G i u) →+ (∀ i, G i v) where
  toFun x i := f i u v h (x i)
  map_zero' := by funext i; exact map_zero _
  map_add' _ _ := by funext i; exact map_add _ _ _

instance : DirectedSystem (fun n => ∀ i, G i n) (piStep f · · ·) where
  map_self := fun {_} x => funext fun i => DirectedSystem.map_self' (f i) (x i)
  map_map := fun {_ _ _} h h' x => funext fun i => DirectedSystem.map_map' (f i) h h' (x i)

/-- Filtered direct limits commute with finite products of abelian groups. -/
noncomputable def directLimitPi :
    DirectLimit (fun n => ∀ i, G i n) (piStep f · · ·) ≃+ (∀ i, DirectLimit (G i) (f i · · ·)) := by
  classical
  let F := fun u v h => piStep f u v h
  let P (n : ℕ) (x : ∀ i, G i n) (i : I) : DirectLimit (G i) (f i · · ·) := ⟦⟨n,x i⟩⟧
  have hP (u v : ℕ) (h : u ≤ v) (x : ∀ i, G i u) : P u x = P v (F u v h x) :=
    funext fun i => DirectLimit.eq_of_le ⟨u,x i⟩ v h
  let H : DirectLimit (fun n => ∀ i, G i n) F →+ (∀ i, DirectLimit (G i) (f i · · ·)) := {
    toFun := DirectLimit.lift F P hP
    map_zero' := by
      rw [DirectLimit.zero_def 0, DirectLimit.lift_def]
      funext i
      exact (DirectLimit.zero_def (f := (f i · · ·)) 0).symm
    map_add' := DirectLimit.induction₂ F fun n x y => by
      rw [DirectLimit.add_def]; simp only [DirectLimit.lift_def]
      funext i
      exact (DirectLimit.add_def (f := (f i · · ·)) n (x i) (y i)).symm }
  apply AddEquiv.ofBijective H
  constructor
  · refine DirectLimit.induction₂ F fun n x y h => ?_
    have hh (i : I) : (⟦⟨n,x i⟩⟧ : DirectLimit (G i) (f i · · ·)) = ⟦⟨n,y i⟩⟧ :=
      congrFun h i
    have he (i : I) : ∃ (n' : ℕ) (h' : n ≤ n'), f i n n' h' (x i) = f i n n' h' (y i) := by
      obtain ⟨j,h₁,h₂,hxy⟩ := Quotient.exact (hh i)
      exact ⟨j,h₁,hxy⟩
    choose j hj hjxy using he
    let N := max n (Finset.univ.sup j)
    have hn : n ≤ N := le_max_left _ _
    have hs (i : I) : j i ≤ N := le_trans (Finset.le_sup (f := j) (Finset.mem_univ i)) (le_max_right _ _)
    apply Quotient.sound
    refine ⟨N, hn, hn, funext (fun i => ?_)⟩
    change f i n N hn (x i) = f i n N hn (y i)
    rw [← DirectedSystem.map_map' (f i) (hj i) (hs i) (x i), hjxy i,
      DirectedSystem.map_map' (f i) (hj i) (hs i) (y i)]
  · intro y
    choose n x hx using fun i => DirectLimit.exists_eq_mk (f := (f i · · ·)) (y i)
    let N := Finset.univ.sup n
    have hn (i : I) : n i ≤ N := Finset.le_sup (f := n) (Finset.mem_univ i)
    refine ⟨⟦⟨N,fun i => f i (n i) N (hn i) (x i)⟩⟧,funext fun i => ?_⟩
    change (⟦⟨N, f i (n i) N (hn i) (x i)⟩⟧ : DirectLimit (G i) (f i · · ·)) = y i
    rw [hx i, ← DirectLimit.eq_of_le ⟨n i,x i⟩ N (hn i)]

#print axioms directLimitPi
end

section Congr
variable {X Y : ℕ → Type*} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
variable (f : ∀ i j, i ≤ j → X i →+ X j) (g : ∀ i j, i ≤ j → Y i →+ Y j)
variable [DirectedSystem X (f · · ·)] [DirectedSystem Y (g · · ·)]

/-- Stagewise compatible isomorphisms yield an isomorphism of direct limits. -/
noncomputable def directLimitAddCongr (e : ∀ i, X i ≃+ Y i)
    (h : ∀ i j hij x, g i j hij (e i x) = e j (f i j hij x)) :
    DirectLimit X (f · · ·) ≃+ DirectLimit Y (g · · ·) := by
  have h' i j hij x : f i j hij ((e i).symm x) = (e j).symm (g i j hij x) := by
    apply (e j).injective
    rw [AddEquiv.apply_symm_apply, ← h, AddEquiv.apply_symm_apply]
  exact { toFun := DirectLimit.map f g (fun i => e i) h
          invFun := DirectLimit.map g f (fun i => (e i).symm) h'
          left_inv := DirectLimit.induction f fun i x => by simp only [DirectLimit.map_def, AddEquiv.symm_apply_apply]
          right_inv := DirectLimit.induction g fun i x => by simp only [DirectLimit.map_def, AddEquiv.apply_symm_apply]
          map_add' := DirectLimit.induction₂ f fun i x y => by
            simp only [DirectLimit.add_def, DirectLimit.map_def, map_add] }
end Congr

section Pullback
variable {X Y : ℕ → Type*} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
variable (g : ∀ i j, i ≤ j → Y i →+ Y j) (e : ∀ i, X i ≃+ Y i)

def pullbackStep (i j : ℕ) (hij : i ≤ j) : X i →+ X j :=
  (e j).symm.toAddMonoidHom.comp ((g i j hij).comp (e i).toAddMonoidHom)

@[simp] theorem pullbackStep_apply (i j : ℕ) (hij : i ≤ j) (x : X i) :
    pullbackStep g e i j hij x = (e j).symm (g i j hij (e i x)) := rfl

instance [DirectedSystem Y (g · · ·)] :
    DirectedSystem X (pullbackStep g e · · ·) where
  map_self := fun {_} x => by
    simp only [pullbackStep_apply, DirectedSystem.map_self' g, AddEquiv.symm_apply_apply]
  map_map := fun {_ _ _} hij hjk x => by
    simp only [pullbackStep_apply,AddEquiv.apply_symm_apply,DirectedSystem.map_map' g]

noncomputable def pullbackDirectLimit [DirectedSystem Y (g · · ·)] :
    DirectLimit X (pullbackStep g e · · ·) ≃+ DirectLimit Y (g · · ·) :=
  directLimitAddCongr (pullbackStep g e) g e (fun _ j _ _ => ((e j).apply_symm_apply _).symm)

end Pullback

end ArithmeticJet
