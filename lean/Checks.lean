import Tables

/-! The pre-oracle tests run on finite domains. All instances for this
search use explicit enumerations and equality, not classical choice. -/
namespace MonusDecision
namespace Raw
variable {n : ℕ}

instance tables : Fintype (Raw n) :=
  Fintype.ofEquiv (Fin n × Fin n × (Fin n → Fin n → Fin n) × (Fin n → Fin n → Fin n))
    { toFun := fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩
      invFun := fun r => (r.z,r.e,r.add,r.mul)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable (r : Raw n)

instance : DecidableLE (Cell r) :=
  fun a b => inferInstanceAs (Decidable (∃ c, b=a+c))

def checkData : Prop :=
  (∀ a : Cell r, 0+a=a) ∧
  (∀ a : Cell r, a+0=a) ∧
  (∀ a b : Cell r, a+b=b+a) ∧
  (∀ a b c : Cell r, a+b+c=a+(b+c)) ∧
  (∀ a : Cell r, 0*a=0) ∧
  (∀ a : Cell r, a*0=0) ∧
  (∀ a : Cell r, 1*a=a) ∧
  (∀ a : Cell r, a*1=a) ∧
  (∀ a b c : Cell r, a*b*c=a*(b*c)) ∧
  (∀ a b c : Cell r, a*(b+c)=a*b+a*c) ∧
  (∀ a b c : Cell r, (a+b)*c=a*c+b*c) ∧
  (∀ a b : Cell r, a ≤ b → b ≤ a → a=b) ∧
  (∀ a : Cell r, a+a+a=a+a)

instance : Decidable (checkData r) := by unfold checkData; infer_instance

theorem laws_iff : Laws r ↔ checkData r := by
  constructor
  · intro l
    exact ⟨l.za,l.az,l.ac,l.aa,l.zm,l.mz,l.em,l.me,l.ma,l.dl,l.dr,l.anti,l.cap⟩
  · rintro ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12⟩
    exact ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12⟩

instance : Decidable (Laws r) := decidable_of_iff' (checkData r) (laws_iff r)
end Raw

#print axioms Raw.laws_iff
end MonusDecision
