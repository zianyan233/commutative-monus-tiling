import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Capped counts on an arbitrary index type, with no finite-support requirement. -/
namespace MonusDecision
inductive Digit | lo | mid | hi deriving DecidableEq
namespace Digit

def val : Digit → ℕ
  | lo => 0
  | mid => 1
  | hi => 2

def cap : ℕ → Digit
  | 0 => lo
  | 1 => mid
  | _ => hi

instance : Fintype Digit where
  elems := {lo,mid,hi}
  complete x := by cases x <;> simp

instance : Zero Digit := ⟨lo⟩
instance : One Digit := ⟨mid⟩
instance : Add Digit := ⟨fun i j => cap (val i + val j)⟩
instance : Mul Digit := ⟨fun i j => cap (val i * val j)⟩
instance : Sub Digit := ⟨fun i j => cap (val i - val j)⟩
instance : LE Digit := ⟨fun i j => val i ≤ val j⟩
instance : DecidableLE Digit := fun i j => inferInstanceAs (Decidable (val i ≤ val j))

instance : AddCommMonoid Digit where
  nsmul := nsmulRec
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide

instance : Monoid Digit where
  npow := npowRec
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide

instance : CommSemiring Digit where
  natCast := Nat.unaryCast
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide
  left_distrib := by decide
  right_distrib := by decide

instance : PartialOrder Digit where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : CanonicallyOrderedAdd Digit where
  le_self_add := by decide
  le_add_self := by decide
  exists_add_of_le := by
    have h : ∀ i j : Digit, i ≤ j → ∃ d, j=i+d := by decide
    exact fun {i j} => h i j

instance : OrderedSub Digit where
  tsub_le_iff_right := by decide


lemma add_zero_iff (a b : Digit) : a+b = 0 ↔ a=0 ∧ b=0 := by
  cases a <;> cases b <;> decide

lemma add_one_iff (a b : Digit) : a+b = 1 ↔ (a=1 ∧ b=0) ∨ (a=0 ∧ b=1) := by
  cases a <;> cases b <;> decide

lemma mul_zero_iff (a b : Digit) : a*b = 0 ↔ a=0 ∨ b=0 := by
  cases a <;> cases b <;> decide

lemma mul_one_iff (a b : Digit) : a*b = 1 ↔ a=1 ∧ b=1 := by
  cases a <;> cases b <;> decide

lemma eq {a b : Digit} (h₀ : a=0 ↔ b=0) (h₁ : a=1 ↔ b=1) : a=b := by
  revert h₀ h₁
  cases a <;> cases b <;> decide

lemma hi_of_ne {a : Digit} (h₀ : a≠0) (h₁ : a≠1) : a=hi := by
  revert h₀ h₁
  cases a <;> decide

@[simp] lemma one_ne_zero : (1:Digit) ≠ 0 := by decide
@[simp] lemma zero_ne_one : (0:Digit) ≠ 1 := by decide
@[simp] lemma hi_add (a : Digit) : hi+a = hi := by cases a <;> decide
@[simp] lemma add_hi (a : Digit) : a+hi = hi := by cases a <;> decide
@[simp] lemma add_twice (a : Digit) : a+a+a = a+a := by cases a <;> decide

open scoped Classical
variable {I J : Type*}

def Single (f : I → Digit) := ∃ i, f i = 1 ∧ ∀ j, j ≠ i → f j = 0

noncomputable def total (f : I → Digit) : Digit :=
  if ∀ i, f i = 0 then 0 else if Single f then 1 else hi

lemma zero_iff (f : I → Digit) : total f = 0 ↔ ∀ i, f i = 0 := by
  unfold total
  split
  · simp_all
  · split <;> simp_all [show hi ≠ (0:Digit) by decide]

lemma one_iff (f : I → Digit) : total f = 1 ↔ Single f := by
  unfold total
  split
  · next h =>
      have n : ¬Single f := by rintro ⟨i,hi',_⟩; exact one_ne_zero (hi'.symm.trans (h i))
      simp [n]
  · split <;> simp_all [show hi ≠ (1:Digit) by decide]

lemma solo (f : I → Digit) (i : I) (h : ∀ j, j ≠ i → f j=0) : total f = f i := by
  apply eq
  · rw [zero_iff]
    exact ⟨fun a => a i, fun a j => if e : j=i then e ▸ a else h j e⟩
  · rw [one_iff]
    constructor
    · rintro ⟨j,hj,_⟩
      by_cases e : j=i
      · rwa [←e]
      exact (one_ne_zero (hj.symm.trans (h j e))).elim
    · exact fun a => ⟨i,a,h⟩

lemma many (f : I → Digit) (i j : I) (h : i≠j) (a : f i≠0) (b : f j≠0) :
    total f = hi := by
  apply hi_of_ne
  · exact fun h0 => a ((zero_iff f).mp h0 i)
  · intro h1
    obtain ⟨k,_,hk⟩ := (one_iff f).mp h1
    by_cases e : i=k
    · exact b (hk _ (by rwa [←e,ne_comm]))
    exact a (hk _ e)

lemma total_plus (f g : I → Digit) :
    total (fun i => f i+g i) = total f + total g := by
  apply eq
  · simp only [zero_iff,add_zero_iff,forall_and]
  · rw [one_iff,add_one_iff,one_iff,one_iff,zero_iff,zero_iff]
    constructor
    · rintro ⟨i,h,k⟩
      have aux (j) (e : j≠i) := (add_zero_iff _ _).mp (k j e)
      rcases (add_one_iff _ _).mp h with a|b
      · exact Or.inl ⟨⟨i,a.1,fun j hj => (aux j hj).1⟩,
          fun j => if e : j=i then e ▸ a.2 else (aux j e).2⟩
      · exact Or.inr ⟨fun j => if e : j=i then e ▸ b.1 else (aux j e).1,
          i,b.2,fun j hj => (aux j hj).2⟩
    · rintro (⟨h,k⟩|⟨h,k⟩)
      · simp only [k,add_zero]; exact h
      · simp only [h,zero_add]; exact k

lemma total_mul (a : Digit) (f : I → Digit) :
    total (fun i => a*f i) = a*total f := by
  by_cases h : a=0
  · rw [h,zero_mul,zero_iff]
    simp
  apply eq
  · simp only [zero_iff,mul_zero_iff,h,false_or]
  · rw [one_iff,mul_one_iff,one_iff]
    constructor
    · rintro ⟨i,x,y⟩
      have k := (mul_one_iff _ _).mp x
      exact ⟨k.1,i,k.2,fun j hj => ((mul_zero_iff _ _).mp (y j hj)).resolve_left h⟩
    · rintro ⟨rfl,k⟩
      simpa using k

lemma mul_total (a : Digit) (f : I → Digit) :
    total (fun i => f i*a) = total f*a := by
  simp only [mul_comm _ a]
  exact total_mul _ _

lemma forward {K L : Type*} (g : K → L → Digit) :
    Single (fun i => total (g i)) → Single (fun j => total (fun i => g i j)) := by
  rintro ⟨i,hi,hk⟩
  obtain ⟨j,hj,hl⟩ := (one_iff _).mp hi
  refine ⟨j,(one_iff _).mpr ⟨i,hj,fun k k' => (zero_iff _).mp (hk k k') j⟩,?_⟩
  intro l l'
  apply (zero_iff _).mpr
  intro k
  by_cases e : k=i
  · rw [e]; exact hl l l'
  exact (zero_iff _).mp (hk k e) l

lemma transpose (f : I → J → Digit) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  apply eq
  · simp only [zero_iff]
    exact forall_comm
  · rw [one_iff,one_iff]
    exact ⟨forward f,forward fun j i => f i j⟩

end Digit
#print axioms Digit.total_plus
#print axioms Digit.total_mul
#print axioms Digit.transpose
end MonusDecision
