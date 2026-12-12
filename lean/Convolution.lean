import Grid

/-! Full capped convolution: no finite-support or countability hypothesis.
The multiplicative unit is the delta at the origin. -/
namespace Domino
open scoped Classical
open MonusDecision
universe u

theorem reindex {X : Type u} (f : X → Digit) (e : X ≃ X) :
    Digit.total (fun i => f (e i)) = Digit.total f := by
  apply Digit.eq
  · rw [Digit.zero_iff,Digit.zero_iff]
    constructor
    · intro h i; obtain ⟨j,rfl⟩ := e.surjective i; exact h j
    · exact fun h i => h (e i)
  · rw [Digit.one_iff,Digit.one_iff]
    constructor
    · rintro ⟨i,h,k⟩
      refine ⟨e i,h,?_⟩
      intro j
      obtain ⟨l,rfl⟩ := e.surjective j
      exact fun t => k l (fun h' => t (congrArg e h'))
    · rintro ⟨i,h,k⟩
      obtain ⟨l,rfl⟩ := e.surjective i
      exact ⟨l,h,fun j hj => k _ (fun t => hj (e.injective t))⟩

structure Conv (X : Type u) where
  val : X → Digit

namespace Conv
variable {X : Type u}

theorem ext {a b : Conv X} (h : ∀ x, a.val x=b.val x) : a=b := by
  cases a; cases b; exact congrArg Conv.mk (funext h)

instance [Finite X] : Finite (Conv X) := by
  let _ := Fintype.ofFinite X
  exact Finite.of_injective Conv.val (fun _ _ h => ext (congrFun h))

instance : Zero (Conv X) := ⟨⟨fun _ => 0⟩⟩
instance : Add (Conv X) := ⟨fun a b => ⟨fun x => a.val x + b.val x⟩⟩
instance : Sub (Conv X) := ⟨fun a b => ⟨fun x => a.val x - b.val x⟩⟩
instance : LE (Conv X) := ⟨fun a b => ∀ x, a.val x ≤ b.val x⟩

@[simp] lemma zero (x : X) : (0 : Conv X).val x=0 := rfl
@[simp] lemma add (a b : Conv X) (x : X) : (a+b).val x=a.val x+b.val x := rfl

instance : AddCommMonoid (Conv X) where
  nsmul := nsmulRec
  zero_add a := ext fun _ => zero_add _
  add_zero a := ext fun _ => add_zero _
  add_assoc a b c := ext fun _ => add_assoc _ _ _
  add_comm a b := ext fun _ => add_comm _ _

instance : PartialOrder (Conv X) where
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k x := (h x).trans (k x)
  le_antisymm _ _ h k := ext fun x => le_antisymm (h x) (k x)

instance : CanonicallyOrderedAdd (Conv X) where
  le_self_add _ _ _ := le_self_add
  le_add_self _ _ _ := le_add_self
  exists_add_of_le := by
    intro a b h
    exact ⟨b-a,ext fun x => (add_tsub_cancel_of_le (h x)).symm⟩

instance : OrderedSub (Conv X) where
  tsub_le_iff_right _ _ _ :=
    ⟨fun h x => tsub_le_iff_right.mp (h x),
     fun h x => tsub_le_iff_right.mpr (h x)⟩

lemma twice (a : Conv X) : a+a+a=a+a := ext fun x => Digit.add_twice (a.val x)

lemma eval_sum {I : Type} (s : Finset I) (f : I → Conv X) (x : X) :
    (∑ i ∈ s, f i).val x = ∑ i ∈ s, (f i).val x :=
  map_sum (⟨⟨fun a : Conv X => a.val x,rfl⟩,fun _ _ => rfl⟩ : Conv X →+ Digit) f s

noncomputable section
variable [AddCommGroup X]

def delta (p : X) : Conv X := ⟨fun x => if x=p then 1 else 0⟩
instance : One (Conv X) := ⟨delta 0⟩
instance : Mul (Conv X) := ⟨fun a b => ⟨fun z => Digit.total fun x => a.val x*b.val (z-x)⟩⟩

theorem prod (a b : Conv X) (z : X) :
    (a*b).val z=Digit.total (fun x => a.val x*b.val (z-x)) := rfl

theorem commute (a b : Conv X) : a*b=b*a := by
  apply ext; intro z
  let e : X ≃ X := ⟨fun t => z-t,fun t => z-t,sub_sub_cancel z,sub_sub_cancel z⟩
  rw [prod,prod,←reindex (fun t => b.val t*a.val (z-t)) e]
  simp only [e,Equiv.coe_fn_mk,sub_sub_cancel,mul_comm (b.val _)]

theorem assoc (a b c : Conv X) : a*b*c = a*(b*c) := by
  apply ext; intro z
  simp only [prod,←Digit.mul_total,←Digit.total_mul,mul_assoc]
  rw [Digit.transpose]
  apply congrArg Digit.total
  funext i
  let e : X ≃ X := ⟨fun t => t+i,fun t => t-i,fun t => add_sub_cancel_right t i,
    fun t => sub_add_cancel t i⟩
  rw [←reindex (fun t => a.val i*(b.val (t-i)*c.val (z-t))) e]
  simp only [e,Equiv.coe_fn_mk,add_sub_cancel_left,sub_sub,add_comm _ i]

lemma translate (p : X) (a : Conv X) (z : X) : (delta p * a).val z = a.val (z-p) := by
  rw [prod,Digit.solo _ p]
  · simp [delta]
  · intro t ht; simp [delta,ht]

instance : Monoid (Conv X) where
  npow := npowRec
  mul_assoc := assoc
  one_mul a := ext fun z => (translate 0 a z).trans (by rw [sub_zero])
  mul_one a := (commute a 1).trans (ext fun z => (translate 0 a z).trans (by rw [sub_zero]))

instance : CommSemiring (Conv X) where
  natCast := Nat.unaryCast
  mul_comm := commute
  zero_mul a := by apply ext; intro z; rw [prod,zero,Digit.zero_iff]; simp
  mul_zero a := by apply ext; intro z; rw [prod,zero,Digit.zero_iff]; simp
  left_distrib a b c := by
    apply ext; intro z; simp only [prod,add,mul_add,Digit.total_plus]
  right_distrib a b c := by
    apply ext; intro z; simp only [prod,add,add_mul,Digit.total_plus]

theorem product_hi (a b : Conv X) (z t : X)
    (h : a.val t = Digit.hi) (k : b.val (z-t)=Digit.hi) : (a*b).val z=Digit.hi := by
  have v : a.val t * b.val (z-t) = Digit.hi := by rw [h,k]; decide
  rw [prod]
  apply Digit.hi_of_ne
  · intro z0; have j := (Digit.zero_iff _).mp z0 t
    exact (by decide : Digit.hi ≠ 0) (v.symm.trans j)
  · intro z1
    obtain ⟨i,hi,rest⟩ := (Digit.one_iff _).mp z1
    by_cases e : t=i
    · subst i; exact (by decide : Digit.hi ≠ 1) (v.symm.trans hi)
    exact (by decide : Digit.hi ≠ 0) (v.symm.trans (rest t e))
end
#print axioms commute
#print axioms assoc
#print axioms instCommSemiring
#print axioms instOrderedSub
#print axioms translate
#print axioms product_hi
end Conv
end Domino
