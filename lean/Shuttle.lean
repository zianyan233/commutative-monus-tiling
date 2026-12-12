import Walk
import Bridge
import Arena
import Mathlib.Algebra.Group.ULift

/-! Two independent flags: q asks that the target be finite and c asks
that it commute. The finite *input* always commutes. -/
namespace Domino
universe u v
variable {I : Type} [Fintype I] (r : Rules I) (q c : Prop)

def Tileable := (¬q → r.Plane) ∧ (q → r.Torus)

def Target (S : Type v) [Semiring S] (finiteOnly commuting : Prop) : Prop :=
  ∃ (C : Type u) (_ : Semiring C) (_ : PartialOrder C) (_ : CanonicallyOrderedAdd C)
    (_ : Sub C) (_ : OrderedSub C) (f : S →+* C), (finiteOnly → Finite C) ∧
      (commuting → ∀ x y : C, x*y=y*x) ∧ Function.Injective f

def Bounded : Prop :=
  ∃ (S : Type u) (_ : CommSemiring S) (_ : PartialOrder S) (_ : CanonicallyOrderedAdd S)
    (_ : Fintype S), Fintype.card S ≤ capBound (Fintype.card I) ∧
    (∀ x : S, x+x+x=x+x) ∧ Stamped r S ∧ Target.{u,u} S q c

theorem read_back {S : Type v} [Semiring S] (cap : ∀ x : S, x+x+x=x+x)
    (m : Stamped r S) (h : Target.{u,v} S q c) : Tileable r q := by
  obtain ⟨C,sem,ord,nat,sub,ms,f,fc,_,inj⟩ := h
  obtain ⟨P,U,V,N,O,M,L,t⟩ := stamp_lift f inj m
  have clip (x : C) : x+x+x=x+x := by
    have a := congrArg f (cap 1)
    simp only [map_add,map_one] at a
    simpa only [add_mul,one_mul] using congrArg (fun z => z*x) a
  obtain ⟨z,hz,tail⟩ := choose_tile clip t.1 t.2.1 (hidden t true) (hidden t false)
  exact ⟨fun _ => r.from_quadrant hz,fun e => r.from_periods hz (tail (fc e))⟩

open Bands

theorem build {G : Type u} [AddCommGroup G] (F : G → I) (v : Bool → G)
    (leg : ∀ d g, r.go d (F g) (F (g+v d))) (fin : q → Finite G) :
    Bounded.{u} r q c := by
  obtain ⟨lo,nat⟩ := natural F v
  let ft := finite F v
  refine ⟨Source F v,inferInstance,lo,nat,ft,size F v,surface F v,label F v r leg,?_⟩
  refine ⟨K G,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    incl F v,?_,fun _ => mul_comm,incl_inj F v⟩
  intro e
  let _ := fin e
  infer_instance

theorem manufacture {G : Type} [AddCommGroup G] (F : G → I) (east north : G)
    (h : ∀ p, r.east (F p) (F (p+east))) (k : ∀ p, r.north (F p) (F (p+north)))
    (fin : q → Finite G) : Bounded.{u} r q c := by
  refine build r q c (fun x : ULift.{u} G => F x.down)
    (fun d => if d then ULift.up east else ULift.up north) ?_ ?_
  · intro d p
    cases d
    · exact k p.down
    · exact h p.down
  · intro e
    let _ := fin e
    infer_instance

theorem forward (h : Tileable r q) : Bounded.{u} r q c := by
  by_cases e : q
  · obtain ⟨m,n,F,s,t⟩ := h.2 e
    exact manufacture r q c F (1,0) (0,1) s t (fun _ => inferInstance)
  · obtain ⟨F,s,t⟩ := h.1 e
    exact manufacture r q c F (1,0) (0,1) s t (fun p => (e p).elim)

theorem reduction : Tileable r q ↔ Bounded.{u} r q c := by
  refine ⟨forward r q c,?_⟩
  rintro ⟨S,sem,lo,nat,ft,_,cap,m,h⟩
  exact read_back r q c cap m h

#print axioms read_back
#print axioms build
#print axioms manufacture
#print axioms forward
#print axioms reduction
end Domino
