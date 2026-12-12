import Grid

/-! Explicit operation tables on a numbered carrier. The type class
Laws consists only of bounded tests; it includes antisymmetry and the
optional multiplicity promise. -/
namespace MonusDecision
universe u

structure Raw (n : ℕ) where
  z : Fin n
  e : Fin n
  add : Fin n → Fin n → Fin n
  mul : Fin n → Fin n → Fin n

namespace Raw
variable {n : ℕ}

instance : Finite (Raw n) := by
  apply Finite.of_injective (fun r : Raw n => (r.z,r.e,r.add,r.mul))
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ t
  simpa using t

structure Cell (r : Raw n) where
  ix : Fin n
  deriving DecidableEq

variable (r : Raw n)

def indices : Cell r ≃ Fin n where
  toFun := Cell.ix
  invFun := Cell.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Cell r) := Fintype.ofEquiv (Fin n) (indices r).symm
instance : Zero (Cell r) := ⟨⟨r.z⟩⟩
instance : One (Cell r) := ⟨⟨r.e⟩⟩
instance : Add (Cell r) := ⟨fun a b => ⟨r.add a.ix b.ix⟩⟩
instance : Mul (Cell r) := ⟨fun a b => ⟨r.mul a.ix b.ix⟩⟩
instance : LE (Cell r) := ⟨fun a b => ∃ c, b=a+c⟩

class Laws : Prop where
  za : ∀ a : Cell r, 0+a=a
  az : ∀ a : Cell r, a+0=a
  ac : ∀ a b : Cell r, a+b=b+a
  aa : ∀ a b c : Cell r, a+b+c=a+(b+c)
  zm : ∀ a : Cell r, 0*a=0
  mz : ∀ a : Cell r, a*0=0
  em : ∀ a : Cell r, 1*a=a
  me : ∀ a : Cell r, a*1=a
  ma : ∀ a b c : Cell r, a*b*c=a*(b*c)
  dl : ∀ a b c : Cell r, a*(b+c)=a*b+a*c
  dr : ∀ a b c : Cell r, (a+b)*c=a*c+b*c
  anti : ∀ a b : Cell r, a ≤ b → b ≤ a → a=b
  cap : ∀ a : Cell r, a+a+a=a+a

instance [Laws r] : Semiring (Cell r) where
  zero_add := Laws.za
  add_zero := Laws.az
  add_comm := Laws.ac
  add_assoc := Laws.aa
  zero_mul := Laws.zm
  mul_zero := Laws.mz
  one_mul := Laws.em
  mul_one := Laws.me
  mul_assoc := Laws.ma
  left_distrib := Laws.dl
  right_distrib := Laws.dr
  nsmul := nsmulRec
  npow := npowRec
  natCast := Nat.unaryCast

instance [Laws r] : PartialOrder (Cell r) where
  le_refl x := ⟨0,(add_zero _).symm⟩
  le_trans x y z := by
    rintro ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,add_assoc _ _ _⟩
  le_antisymm := Laws.anti

instance [Laws r] : CanonicallyOrderedAdd (Cell r) where
  le_self_add _ y := ⟨y,rfl⟩
  le_add_self x y := ⟨y,add_comm y x⟩
  exists_add_of_le := fun {_ _} h => h

variable {S : Type u} [Semiring S] (e : S ≃ Fin n)

def encode : Raw n where
  z := e 0
  e := e 1
  add i j := e (e.symm i + e.symm j)
  mul i j := e (e.symm i * e.symm j)

def number : S ≃ Cell (encode e) := e.trans (indices (encode e)).symm

lemma number_zero : number e 0 = 0 := rfl
lemma number_one : number e 1 = 1 := rfl
lemma number_add (x y : S) : number e (x+y) = number e x+number e y := by
  change Cell.mk (e (x+y)) = Cell.mk (e (e.symm (e x)+e.symm (e y)))
  rw [e.symm_apply_apply,e.symm_apply_apply]
lemma number_mul (x y : S) : number e (x*y) = number e x*number e y := by
  change Cell.mk (e (x*y)) = Cell.mk (e (e.symm (e x)*e.symm (e y)))
  rw [e.symm_apply_apply,e.symm_apply_apply]

lemma den_zero : (number e).symm 0 = 0 := (number e).symm_apply_apply 0
lemma den_one : (number e).symm 1 = 1 := (number e).symm_apply_apply 1
lemma den_add (x y : Cell (encode e)) :
    (number e).symm (x+y) = (number e).symm x+(number e).symm y := by
  apply (number e).injective
  rw [Equiv.apply_symm_apply,number_add,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

lemma den_mul (x y : Cell (encode e)) :
    (number e).symm (x*y) = (number e).symm x*(number e).symm y := by
  apply (number e).injective
  rw [Equiv.apply_symm_apply,number_mul,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

lemma den_le [PartialOrder S] [CanonicallyOrderedAdd S] {x y : Cell (encode e)}
    (h : x ≤ y) : (number e).symm x ≤ (number e).symm y := by
  obtain ⟨z,rfl⟩ := h
  rw [den_add]
  exact le_self_add

theorem encode_laws [PartialOrder S] [CanonicallyOrderedAdd S]
    (twice : ∀ x : S, x+x+x=x+x) : Laws (encode e) := by
  constructor
  all_goals
    intros
    apply (number e).symm.injective
    try simp only [den_zero,den_one,den_add,den_mul,zero_add,add_zero,
      zero_mul,mul_zero,one_mul,mul_one,mul_assoc,mul_add,add_mul,twice]
  · exact add_comm _ _
  · exact add_assoc _ _ _
  · exact le_antisymm (den_le e (by assumption)) (den_le e (by assumption))

def renumber [Laws (encode e)] : S →+* Cell (encode e) where
  toFun := number e
  map_zero' := number_zero e
  map_one' := number_one e
  map_add' := number_add e
  map_mul' := number_mul e

def interpret [Laws (encode e)] : Cell (encode e) →+* S where
  toFun := (number e).symm
  map_zero' := den_zero e
  map_one' := den_one e
  map_add' := den_add e
  map_mul' := den_mul e

#print axioms encode_laws
#print axioms renumber
#print axioms interpret
end Raw
end MonusDecision
