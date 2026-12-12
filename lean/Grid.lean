import Count
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finite.Sigma
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Prod

namespace Domino

structure Rules (I : Type) where
  east : I → I → Bool
  north : I → I → Bool

namespace Rules
variable {I : Type} (r : Rules I)

def Valid (a b : ℕ → ℕ → I) : Prop :=
  (∀ x y, r.east (a x y) (b (x+1) y)) ∧
  (∀ x y, r.north (a x y) (b x (y+1)))

def Plane : Prop := ∃ c : ℤ × ℤ → I,
  (∀ p, r.east (c p) (c (p+((1,0):ℤ × ℤ)))) ∧
  (∀ p, r.north (c p) (c (p+((0,1):ℤ × ℤ))))

def Torus : Prop := ∃ m n : ℕ, ∃ c : Fin (m+1) × Fin (n+1) → I,
  (∀ p, r.east (c p) (c (p+(1,0)))) ∧
  (∀ p, r.north (c p) (c (p+(0,1))))

def Tail (c : ℕ → ℕ → I) : Prop :=
  (∃ a k : ℕ, ∀ i j, c (a+i+(k+1)) j = c (a+i) j) ∧
  (∃ b l : ℕ, ∀ i j, c i (b+j+(l+1)) = c i (b+j))

end Rules
end Domino
