import Tiles
import Palette

/-! A finite subsemiring in the marked model. Its natural order,
not an order promise about ambient complements, is used as input. -/
namespace Domino
open scoped Classical
noncomputable section

def capBound (n : ℕ) := 3 ^ (7*n+22)

namespace Bands
variable {G : Type*} {I : Type} [AddCommGroup G]
variable (F : G → I) (v : Bool → G)

abbrev Pos := Bool ⊕ (Bool × Bool)
abbrev Neg (I : Type) := Bool ⊕ I

def positive : Pos → K G
  | .inl a => N true a
  | .inr (d,r) => M (v d) r
def negative : Neg I → K G
  | .inl a => N false a
  | .inr i => P F i

lemma pos (p : Pos) : thick true (positive v p) := by
  rcases p with r|⟨d,r⟩
  · exact thick_N _ _
  · exact thick_M _ _

omit [AddCommGroup G] in
lemma neg (p : Neg I) : thick false (negative F p) := by
  rcases p with r|i
  · exact thick_N _ _
  · exact P_thick _ _

def model : Palette (K G) Pos (Neg I) where
  top := fog
  p := positive v
  n := negative F
  top_top := self_fog
  top_p i := sat_fog (pos v i)
  top_n i := sat_fog (neg F i)
  pp i j := sat (pos v i) (pos v j)
  nn i j := sat (neg F i) (neg F j)

abbrev Source := (model F v).T

def incl : Source F v →+* K G := (model F v).algebra.subtype

lemma incl_inj : Function.Injective (incl F v) := fun _ _ e => Subtype.ext e

lemma surface (x : Source F v) : x+x+x=x+x := by
  apply incl_inj F v
  simp only [map_add,Conv.twice]

lemma anti {x y : Source F v} (h : ∃ a, y=x+a) (k : ∃ b, x=y+b) : x=y := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  apply incl_inj
  apply le_antisymm
  · rw [ha,map_add]; exact le_self_add
  · rw [hb,map_add]; exact le_self_add

lemma make_internal {S : Type*} [Semiring S]
    (order : ∀ {x y : S}, (∃ a, y=x+a) → (∃ b, x=y+b) → x=y) :
    ∃ _ : PartialOrder S, CanonicallyOrderedAdd S := by
  let lo : PartialOrder S :=
    { le := fun x y => ∃ a, y=x+a
      le_refl := fun x => ⟨0,(add_zero x).symm⟩
      le_trans := by
        rintro _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
        exact ⟨a+b,add_assoc _ _ _⟩
      le_antisymm := fun _ _ h k => order h k }
  refine ⟨lo,?_⟩
  exact { le_self_add := fun _ b => ⟨b,rfl⟩
          le_add_self := fun a b => ⟨b,add_comm b a⟩
          exists_add_of_le := fun {_ _} h => h }

lemma natural : ∃ lo : PartialOrder (Source F v), @CanonicallyOrderedAdd (Source F v) _ lo.toLE :=
  make_internal (anti F v)

variable [Fintype I]

@[instance_reducible] def finite : Fintype (Source F v) := (model F v).finite Conv.twice

theorem size [Fintype (Source F v)] :
    Fintype.card (Source F v) ≤ capBound (Fintype.card I) := by
  apply ((model F v).bound Conv.twice).trans
  unfold capBound
  apply Nat.pow_le_pow_right (by decide)
  change (Fintype.card (Bool ⊕ (Bool × Bool))+1)*(Fintype.card (Bool ⊕ I)+1)+1 ≤ _
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_sum,show Fintype.card Bool=2 by decide]
  omega

theorem label (r : Rules I) (legal : ∀ d g, r.go d (F g) (F (g+v d))) :
    Stamped r (Source F v) := by
  let a (i : Pos) : Source F v := ⟨positive v i,(model F v).p_mem i⟩
  let b (i : Neg I) : Source F v := ⟨negative F i,(model F v).n_mem i⟩
  refine ⟨fun i => b (.inr i), b (.inl false), b (.inl true),
    a (.inl true), a (.inl false),fun d => a (.inr (d,true)),fun d => a (.inr (d,false)),?_⟩
  apply (test_map (incl F v) (incl_inj F v)).mp
  exact stamps r F v legal

end Bands
end
#print axioms Bands.model
#print axioms Bands.natural
#print axioms Bands.size
#print axioms Bands.label
end Domino
