import Grid
import Mathlib.Order.Zorn

/-! Choosing one visible piece in every translate of a cover.
This is an additive argument only: the lower ideal is not required
to be closed under multiplication by semiring elements. -/
namespace Domino
universe u
variable {S : Type u} [AddCommMonoid S] [PartialOrder S] [CanonicallyOrderedAdd S]
variable {z : S} {J : Set S}

structure Cut (z : S) (J : Set S) : Prop where
  zero : 0 ∈ J
  down : ∀ {x y : S}, x ≤ y → y ∈ J → x ∈ J
  plus : ∀ {x y : S}, x ∈ J → y ∈ J → x+y ∈ J
  miss : z ∉ J

def shade (z : S) : Set S := {x | z+x=z}

lemma shade_cut (h : z+z≠z) : Cut z (shade z) where
  zero := add_zero z
  down := by
    intro x y hxy hy
    exact le_antisymm ((add_le_add le_rfl hxy).trans_eq hy) le_self_add
  plus := by
    intro x y hx hy
    change z+x=z at hx
    change z+(x+y)=z
    rw [←add_assoc,hx]
    exact hy
  miss := h

theorem maximal_cut (h : z+z≠z) :
    ∃ J : Set S, shade z ⊆ J ∧ Maximal (Cut z) J := by
  apply zorn_subset_nonempty {L | Cut z L} _ _ (shade_cut h)
  intro c hc ch ne
  obtain ⟨a,ha⟩ := ne
  refine ⟨⋃₀ c,?_,fun i hi x hx => Set.mem_sUnion.mpr ⟨i,hi,hx⟩⟩
  change Cut z _
  have good (i) (hi : i∈c) : Cut z i := hc hi
  constructor
  · exact Set.mem_sUnion.mpr ⟨a,ha,(good a ha).zero⟩
  · intro x y hxy hy
    obtain ⟨i,hi,hy'⟩ := Set.mem_sUnion.mp hy
    exact Set.mem_sUnion.mpr ⟨i,hi,(good i hi).down hxy hy'⟩
  · intro x y hx hy
    obtain ⟨i,hi,hx'⟩ := Set.mem_sUnion.mp hx
    obtain ⟨j,hj,hy'⟩ := Set.mem_sUnion.mp hy
    rcases ch.total hi hj with e|e
    · exact Set.mem_sUnion.mpr ⟨j,hj,(good j hj).plus (e hx') hy'⟩
    · exact Set.mem_sUnion.mpr ⟨i,hi,(good i hi).plus hx' (e hy')⟩
  · intro hz
    obtain ⟨i,hi,hz'⟩ := Set.mem_sUnion.mp hz
    exact (good i hi).miss hz'

variable (cap : ∀ x : S, x+x+x=x+x)
include cap

lemma outside (maxi : Maximal (Cut z) J) {x : S} (hx : x ∉ J) :
    ∃ j ∈ J, z ≤ j+(x+x) := by
  by_contra h
  let L : Set S := {a | ∃ j ∈ J, a ≤ j+(x+x)}
  have inc : J ⊆ L := fun a ha => ⟨a,ha,le_self_add⟩
  have law : Cut z L := by
    refine ⟨inc maxi.1.zero,?_,?_,h⟩
    · rintro a b hab ⟨j,hj,hb⟩
      exact ⟨j,hj,hab.trans hb⟩
    · rintro a b ⟨i,hi,ha⟩ ⟨j,hj,hb⟩
      refine ⟨i+j,maxi.1.plus hi hj,(add_le_add ha hb).trans_eq ?_⟩
      rw [add_add_add_comm,←add_assoc (x+x) x x,cap,cap]
  have hxl : x ∈ L := ⟨0,maxi.1.zero,by rw [zero_add]; exact le_self_add⟩
  exact hx (maxi.2 law inc hxl)

variable [Sub S] [OrderedSub S]
omit cap in
lemma cut_split {x a b : S} (h : x ≤ a+b) :
    ∃ u v, u ≤ a ∧ v ≤ b ∧ x = u+v :=
  ⟨x-(x-a),x-a,tsub_tsub_le,tsub_le_iff_left.mpr h,
    (tsub_add_cancel_of_le tsub_le_self).symm⟩

omit cap in
lemma part_outside (cut : Cut z J) {x a b : S} (hx : x∉J) (h : x≤a+b) :
    (∃ u, u∉J ∧ u≤a ∧ u≤x) ∨ (∃ v, v∉J ∧ v≤b ∧ v≤x) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := cut_split h
  by_cases h' : u∈J
  · exact Or.inr ⟨v,fun e => hx (cut.plus h' e),hv,le_add_self⟩
  · exact Or.inl ⟨u,h',hu,le_self_add⟩

lemma common (maxi : Maximal (Cut z) J) {x y : S} (hx : x∉J) (hy : y∉J) :
    ∃ t, t∉J ∧ t≤x ∧ t≤y := by
  have sub (a s : S) (ha : a∉J) (hs : s∉J) (b : s≤z) :
      ∃ t, t∉J ∧ t≤a ∧ t≤s := by
    obtain ⟨j,hj,u⟩ := outside cap maxi ha
    rcases part_outside maxi.1 hs (b.trans u) with ⟨t,ht,le,_⟩|⟨t,ht,l,k⟩
    · exact False.elim (ht (maxi.1.down le hj))
    · rcases part_outside maxi.1 ht l with ⟨w,hw,wa,wt⟩|⟨w,hw,wa,wt⟩ <;>
        exact ⟨w,hw,wa,wt.trans k⟩
  obtain ⟨u,hu,ux,uz⟩ := sub x z hx maxi.1.miss le_rfl
  obtain ⟨t,ht,ty,tu⟩ := sub y u hy hu uz
  exact ⟨t,ht,tu.trans ux,ty⟩

theorem exclusive (sh : shade z ⊆ J) (maxi : Maximal (Cut z) J)
    {x y : S} (hx : x∉J) (hy : y∉J) (b : x+y≤z) : False := by
  obtain ⟨t,ht,tx,ty⟩ := common cap maxi hx hy
  obtain ⟨v,hv⟩ := exists_add_of_le ((add_le_add tx ty).trans b)
  apply ht
  apply sh
  change z+t=z
  rw [hv,add_right_comm,cap]

#print axioms maximal_cut
#print axioms common
#print axioms exclusive
end Domino
