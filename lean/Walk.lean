import Selector
import Stencil
import Mathlib.Data.Fintype.Pigeonhole

/-! Horizontal actions multiply on the left; vertical actions multiply
on the right. Hence they commute by associativity in *any* target. -/
namespace Domino
universe u
variable {I : Type} [Fintype I] {S : Type u} [Semiring S]
variable {r : Rules I} {P : I → S} {T a b : S}

def walk (a b : S) (i j : ℕ) : S →+ S where
  toFun x := a^i*x*b^j
  map_zero' := by simp
  map_add' x y := by simp only [mul_add,add_mul]

lemma walk_eq (a b : S) (i j : ℕ) (x : S) : walk a b i j x = a^i*x*b^j := rfl

lemma east_step (a b : S) (i j : ℕ) (x : S) :
    walk a b (i+1) j x = walk a b i j (act true a x) := by
  simp only [walk_eq,act,if_true,pow_succ,mul_assoc]

lemma north_step (a b : S) (i j : ℕ) (x : S) :
    walk a b i (j+1) x = walk a b i j (act false b x) := by
  simp [walk_eq,act,pow_succ',mul_assoc]

lemma repeats [Finite S] (a : S) : ∃ u k : ℕ, ∀ i : ℕ, a^(u+i+(k+1)) = a^(u+i) := by
  obtain ⟨x,y,n,e⟩ := Finite.exists_ne_map_eq_of_infinite fun j : ℕ => a^j
  have rep : ∃ u v : ℕ, u < v ∧ a^u=a^v := by
    rcases lt_or_gt_of_ne n with t|t
    · exact ⟨x,y,t,e⟩
    · exact ⟨y,x,t,e.symm⟩
  obtain ⟨u,v,l,h⟩ := rep
  refine ⟨u,v-u-1,fun i => ?_⟩
  rw [show u+i+(v-u-1+1)=v+i by omega,pow_add,pow_add,h]

variable [PartialOrder S] [CanonicallyOrderedAdd S]

lemma app_mono (f : S →+ S) {x y : S} (h : x ≤ y) : f x ≤ f y := by
  obtain ⟨c,rfl⟩ := exists_add_of_le h
  rw [map_add]; exact le_self_add

structure Guard (T W : S) (f : S →+ S) : Prop where
  background : f T ≤ T
  fixed : T+f W=T+W

lemma next_guard {d : Bool} {q : S} (tt : T+T=T) (h : Step r P T d q)
    (f g : S →+ S) (hg : ∀ x, g x = f (act d q x))
    (hf : Guard T (∑ i, P i) f) : Guard T (∑ i, P i) g := by
  have drain : T + f T = T := le_antisymm ((add_le_add le_rfl hf.background).trans_eq tt) le_self_add
  constructor
  · rw [hg]; exact (app_mono f h.noise).trans hf.background
  · rw [hg,←hf.fixed]
    apply le_antisymm
    · have w := add_le_add (le_refl T) (app_mono f h.upper)
      rw [map_add,←add_assoc,drain] at w
      exact w
    · have w := add_le_add (le_refl T) (app_mono f h.lower)
      rw [map_add,←add_assoc,drain] at w
      exact w

theorem walk_guard (tt : T+T=T) (h : Step r P T true a) (k : Step r P T false b)
    (i j : ℕ) : Guard T (∑ x, P x) (walk a b i j) := by
  induction j with
  | succ j ih => exact next_guard tt k _ _ (north_step a b i j) ih
  | zero =>
    induction i with
    | succ i ih => exact next_guard tt h _ _ (east_step a b i 0) ih
    | zero => constructor <;> simp [walk_eq]

variable {z : S} {J : Set S}

omit [Fintype I] [CanonicallyOrderedAdd S] in
lemma Cut.pick (cut : Cut z J) {s : Finset I} {g : I → S} (h : (∑ i ∈ s, g i) ∉ J) :
    ∃ i ∈ s, g i ∉ J := by
  classical
  by_contra! all
  apply h
  clear h
  induction s using Finset.induction_on with
  | empty => simpa using cut.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact cut.plus (all i (Finset.mem_insert_self _ _))
      (ih fun j hj => all j (Finset.mem_insert_of_mem hj))

lemma pair_le {i j : I} (ne : i≠j) (g : I → S) :
    g i + g j ≤ ∑ x, g x := by
  classical
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_univ _⟩
  rw [←Finset.add_sum_erase Finset.univ g (Finset.mem_univ i),←Finset.add_sum_erase _ g hj,←add_assoc]
  exact le_self_add

lemma predecessor {d : Bool} {q : S} (step : Step r P T d q)
    (f : S →+ S) (keep : f T ≤ T) (cut : Cut z J) (jt : T∈J)
    {i : I} (hi : f (act d q (P i)) ∉ J) :
    ∃ j, r.go d j i ∧ f (P j) ∉ J := by
  have h : (∑ j ∈ back r d i, f (P j)) ∉ J := by
    intro no
    apply hi
    apply cut.down (app_mono f (step.local_rule i))
    simp only [map_add,map_sum]
    exact cut.plus (cut.down keep jt) (cut.plus no no)
  obtain ⟨j,hj,v⟩ := cut.pick h
  exact ⟨j,(Finset.mem_filter.mp hj).2,v⟩

variable [Sub S] [OrderedSub S]

theorem choose_tile (cap : ∀ x : S, x+x+x=x+x)
    (tt : T+T=T) (m : T+(∑ i,P i)+(T+(∑ i,P i)) ≠ T+(∑ i,P i))
    (h : Step r P T true a) (k : Step r P T false b) :
    ∃ c : ℕ → ℕ → I, r.Valid c c ∧ (Finite S → Rules.Tail c) := by
  obtain ⟨J,sh,maxi⟩ := maximal_cut m
  have jt : T∈J := sh (by change T+(∑ i,P i)+T=T+(∑ i,P i); rw [add_right_comm,tt])
  have guard := walk_guard tt h k
  have pick (i j : ℕ) : ∃! u, walk a b i j (P u) ∉ J := by
    let f := walk a b i j
    have fix := (guard i j).fixed
    have out : (∑ u, f (P u)) ∉ J := by
      intro no
      apply maxi.1.miss
      rw [←fix,map_sum]
      exact maxi.1.plus jt no
    obtain ⟨u,_,hu⟩ := maxi.1.pick out
    refine ⟨u,hu,fun v hv => ?_⟩
    by_contra ne
    refine exclusive cap sh maxi hv hu ?_
    rw [←fix,map_sum]
    exact (pair_le ne (fun l => f (P l))).trans le_add_self
  let c i j := (pick i j).choose
  have out (i j : ℕ) : walk a b i j (P (c i j)) ∉ J := (pick i j).choose_spec.1
  have unique (i j : ℕ) (u : I) (v : walk a b i j (P u)∉J) : u=c i j :=
    (pick i j).choose_spec.2 u v
  refine ⟨c,⟨?_,?_⟩,?_⟩
  · intro i j
    have hh := out (i+1) j
    rw [east_step] at hh
    obtain ⟨u,g,v⟩ := predecessor h _ (guard i j).background maxi.1 jt hh
    rw [unique i j u v] at g
    exact g
  · intro i j
    have hh := out i (j+1)
    rw [north_step] at hh
    obtain ⟨u,g,v⟩ := predecessor k _ (guard i j).background maxi.1 jt hh
    rw [unique i j u v] at g
    exact g
  · intro fin
    obtain ⟨x,p,hx⟩ := repeats a
    obtain ⟨y,q,hy⟩ := repeats b
    refine ⟨⟨x,p,fun i j => unique _ _ _ ?_⟩,⟨y,q,fun i j => unique _ _ _ ?_⟩⟩
    · have l := out (x+i+(p+1)) j
      rwa [walk_eq,hx] at l
    · have l := out i (y+j+(q+1))
      rwa [walk_eq,hy] at l

#print axioms repeats
#print axioms walk_guard
#print axioms predecessor
#print axioms choose_tile
end Domino
