import Grid

/-! The filter on a finite semiring table consists only of equalities
and a disequality of semiring expressions. No order is reflected. -/
namespace Domino
universe u v
variable {S : Type u} {B : Type v} {I : Type} [Fintype I]
variable [Semiring S] [Semiring B]

def act (d : Bool) (m x : S) := if d then m*x else x*m

lemma act_add (d : Bool) (m x y : S) :
    act d m (x+y)=act d m x + act d m y := by cases d <;> simp [act,mul_add,add_mul]

lemma act_plus (d : Bool) (m n x : S) :
    act d (m+n) x=act d m x + act d n x := by cases d <;> simp [act,mul_add,add_mul]

def Rules.go (r : Rules I) (d : Bool) := if d then r.east else r.north

def back (r : Rules I) (d : Bool) (i : I) : Finset I :=
  Finset.univ.filter fun j => r.go d j i

def test (r : Rules I) (P : I → S) (U V N O : S) (M L : Bool → S) : Prop :=
  let T := U+V
  let W := ∑ i, P i
  T+T=T ∧ T+W+(T+W)≠T+W ∧
  ∀ d, M d+O=L d+N ∧
    T + act d (M d) W=T+W ∧ T + act d N W=T ∧
    T + act d (M d) U=T ∧ T + act d (L d) V=T ∧
    ∀ i, let f := ∑ j ∈ back r d i, P j
         T+(f+f) + act d (M d) (P i) = T+(f+f)

def Stamped (r : Rules I) (S : Type u) [Semiring S] :=
  ∃ P : I → S, ∃ U V N O : S, ∃ M L : Bool → S, test r P U V N O M L

instance [DecidableEq S] [Fintype S] [DecidableEq I] (r : Rules I) :
    Decidable (Stamped r S) := by unfold Stamped test; infer_instance

lemma map_act (f : S →+* B) (d : Bool) (m x : S) :
    f (act d m x) = act d (f m) (f x) := by cases d <;> simp [act]

lemma test_map (f : S →+* B) (hf : Function.Injective f)
    {r : Rules I} {P : I → S} {U V N O : S} {M L : Bool → S} :
    test r (f ∘ P) (f U) (f V) (f N) (f O) (f ∘ M) (f ∘ L) ↔ test r P U V N O M L := by
  simp only [test, Function.comp_apply, ←map_act, ←map_sum, ←map_add, hf.eq_iff,ne_eq]

lemma stamp_lift {r : Rules I} (f : S →+* B) (hf : Function.Injective f)
    (h : Stamped r S) : Stamped r B := by
  obtain ⟨P,U,V,N,O,M,L,t⟩ := h
  exact ⟨_,_,_,_,_,_,_,(test_map f hf).mpr t⟩

section Ordered
variable [PartialOrder S] [CanonicallyOrderedAdd S] [Sub S] [OrderedSub S]

omit [Sub S] [OrderedSub S] in
lemma mono_act (d : Bool) {m n x y : S} (h : m≤n) (k : x≤y) :
    act d m x ≤ act d n y := by
  obtain ⟨a,rfl⟩ := exists_add_of_le h
  obtain ⟨b,rfl⟩ := exists_add_of_le k
  rw [act_plus,act_add]
  exact le_self_add.trans le_self_add

structure Step (r : Rules I) (P : I → S) (T : S) (d : Bool) (q : S) : Prop where
  noise : act d q T ≤ T
  lower : (∑ i, P i) ≤ T+act d q (∑ i,P i)
  upper : act d q (∑ i, P i) ≤ T+(∑ i,P i)
  local_rule : ∀ i, let f := ∑ j ∈ back r d i, P j
                    act d q (P i) ≤ T+(f+f)

theorem hidden {r : Rules I} {P : I → S} {U V N O : S} {M L : Bool → S}
    (h : test r P U V N O M L) (d : Bool) : Step r P (U+V) d (M d - N) := by
  obtain ⟨tt,_,all⟩ := h
  obtain ⟨e,w,n,u,v,t⟩ := all d
  have q₀ : M d - N ≤ M d := tsub_le_self
  have q₁ : M d - N ≤ L d := tsub_le_iff_right.mpr (e ▸ (le_self_add : M d ≤ M d+O))
  constructor
  · rw [act_add]
    refine (add_le_add (mono_act d q₀ le_rfl) (mono_act d q₁ le_rfl)).trans ?_
    exact (add_le_add (le_add_self.trans_eq u) (le_add_self.trans_eq v)).trans_eq tt
  · let W := ∑ i, P i
    have fill : M d ≤ N + (M d-N) := le_add_tsub
    have k := mono_act d fill (le_rfl : W≤W)
    rw [act_plus] at k
    calc
      W ≤ U+V+act d (M d) W := le_add_self.trans_eq w.symm
      _ ≤ U+V + (act d N W + act d (M d-N) W) := add_le_add le_rfl k
      _ = _ := by unfold W; rw [←add_assoc,n]
  · exact (mono_act d q₀ le_rfl).trans (le_add_self.trans_eq w)
  · intro i
    exact (mono_act d q₀ le_rfl).trans (le_add_self.trans_eq (t i))

end Ordered

#print axioms test_map
#print axioms stamp_lift
#print axioms hidden
end Domino
