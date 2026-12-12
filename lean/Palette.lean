import Grid
import Mathlib.Algebra.Ring.Subsemiring.Basic
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-! A finite source. Products reduce to either the distinguished
saturation element or one positive and one negative factor. -/
namespace Domino
open scoped Classical
open MonusDecision
universe u

structure Palette (S : Type u) [CommSemiring S] (A B : Type) where
  top : S
  p : A → S
  n : B → S
  top_top : top*top=top
  top_p : ∀ i, top*p i=top
  top_n : ∀ j, top*n j=top
  pp : ∀ i j, p i*p j=top
  nn : ∀ i j, n i*n j=top

namespace Palette
noncomputable section
variable {S : Type u} [CommSemiring S] {A B : Type}
variable (g : Palette S A B)

def factor {D : Type} (f : D → S) : Option D → S
  | none => 1
  | some k => f k

abbrev Code (A B : Type) := Option (Option A × Option B)
def word : Code A B → S
  | none => g.top
  | some (i,j) => factor g.p i * factor g.n j

lemma absorb_p (i : Option A) : g.top * factor g.p i = g.top := by
  cases i
  · exact mul_one _
  · exact g.top_p _

lemma absorb_n (j : Option B) : g.top * factor g.n j = g.top := by
  cases j
  · exact mul_one _
  · exact g.top_n _

lemma absorb (k : Code A B) : g.top * g.word k = g.top := by
  rcases k with _|⟨i,j⟩
  · exact g.top_top
  · rw [word,←mul_assoc,g.absorb_p,g.absorb_n]

lemma reduce {D : Type} (f : D → S) (h : ∀ i j, f i*f j=g.top) (i j : Option D) :
    factor f i * factor f j = g.top ∨ ∃ k, factor f i * factor f j = factor f k := by
  rcases i with _|i
  · exact .inr ⟨j,one_mul _⟩
  rcases j with _|j
  · exact .inr ⟨some i,mul_one _⟩
  exact .inl (h i j)

lemma times (x y : Code A B) : ∃ w, g.word x * g.word y = g.word w := by
  rcases x with _|⟨i,j⟩
  · exact ⟨none,g.absorb y⟩
  rcases y with _|⟨k,l⟩
  · exact ⟨none,(mul_comm _ _).trans (g.absorb _)⟩
  rw [word,word,mul_mul_mul_comm]
  rcases g.reduce g.p g.pp i k with hp|⟨a,hp⟩
  · exact ⟨none,by rw [hp,←mul_assoc,g.absorb_n,g.absorb_n,word]⟩
  rcases g.reduce g.n g.nn j l with hn|⟨b,hn⟩
  · exact ⟨none,by rw [hp,hn,mul_comm,g.absorb_p,word]⟩
  exact ⟨some (a,b),by rw [hp,hn,word]⟩

def span := AddSubmonoid.closure (Set.range g.word)

lemma in_span (x : Code A B) : g.word x ∈ g.span :=
  AddSubmonoid.subset_closure ⟨x,rfl⟩

lemma span_times {x y : S} (hx : x ∈ g.span) (hy : y ∈ g.span) : x*y ∈ g.span := by
  unfold span at hx hy
  induction hx using AddSubmonoid.closure_induction with
  | mem u hu =>
    induction hy using AddSubmonoid.closure_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hu
      obtain ⟨j,rfl⟩ := hv
      obtain ⟨k,hk⟩ := g.times i j
      rw [hk]; exact g.in_span k
    | zero => rw [mul_zero]; exact g.span.zero_mem
    | add _ _ _ _ f h => rw [mul_add]; exact g.span.add_mem f h
  | zero => rw [zero_mul]; exact g.span.zero_mem
  | add _ _ _ _ f h => rw [add_mul]; exact g.span.add_mem f h

def algebra : Subsemiring S where
  carrier := g.span
  zero_mem' := g.span.zero_mem
  add_mem' := g.span.add_mem
  mul_mem' := g.span_times
  one_mem' := by change (1:S) ∈ g.span; simpa only [word,factor,mul_one] using g.in_span (some (none,none))

abbrev T := ↥g.algebra

lemma p_mem (i : A) : g.p i ∈ g.algebra := by
  change g.p i ∈ g.span
  simpa only [word,factor,mul_one] using g.in_span (some (some i,none))

lemma n_mem (i : B) : g.n i ∈ g.algebra := by
  change g.n i ∈ g.span
  simpa only [word,factor,one_mul] using g.in_span (some (none,some i))

variable [Fintype A] [Fintype B]

def pool := Finset.univ.image g.word

lemma pool_size : g.pool.card ≤ (Fintype.card A+1)*(Fintype.card B+1)+1 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ,Fintype.card_option,Fintype.card_prod,
    Fintype.card_option,Fintype.card_option]

lemma clip (cap : ∀ x : S, x+x+x=x+x) (a : S) (n : ℕ) :
    (Digit.cap n).val • a=n • a := by
  have h (m : ℕ) : (m+2) • a=a+a := by
    induction m with
    | zero => rw [zero_add,two_nsmul]
    | succ m ih => rw [Nat.succ_add,succ_nsmul,ih,cap]
  match n with
  | 0 | 1 => rfl
  | m+2 => change 2 • a = _; rw [two_nsmul,h]

def combos := Finset.univ.image
    (fun f : (g.pool → Digit) => ∑ z : g.pool, (f z).val • z.val)

lemma combos_mem (cap : ∀ x : S, x+x+x=x+x) (x : g.T) : x.val ∈ g.combos := by
  have inc : Set.range g.word ⊆ (↑(g.pool) : Set S) := by
    rintro _ ⟨i,rfl⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have xp : x.val ∈ g.span := x.property
  obtain ⟨f,_,hf⟩ := AddSubmonoid.mem_closure_finset.mp (AddSubmonoid.closure_mono inc xp)
  refine Finset.mem_image.mpr ⟨fun z => Digit.cap (f z.val),Finset.mem_univ _,?_⟩
  simp only [clip cap]
  rw [Finset.univ_eq_attach]
  exact (g.pool.sum_attach fun z => f z • z).trans hf

def index (cap : ∀ x : S, x+x+x=x+x) (x : g.T) : ↥g.combos := ⟨x.val,g.combos_mem cap x⟩

lemma index_inj (cap : ∀ x : S, x+x+x=x+x) : Function.Injective (g.index cap) :=
  fun _ _ h => Subtype.ext (congrArg (fun i : ↥g.combos => i.val) h)

@[instance_reducible] def finite (cap : ∀ x : S, x+x+x=x+x) : Fintype g.T :=
  Fintype.ofInjective (g.index cap) (g.index_inj cap)

theorem bound [Fintype g.T] (cap : ∀ x : S, x+x+x=x+x) :
    Fintype.card g.T ≤ 3^((Fintype.card A+1)*(Fintype.card B+1)+1) := by
  refine (Fintype.card_le_of_injective _ (g.index_inj cap)).trans ?_
  rw [Fintype.card_coe]
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_coe,show Fintype.card Digit=3 by decide]
  exact Nat.pow_le_pow_right (by decide) g.pool_size

end
#print axioms times
#print axioms algebra
#print axioms combos_mem
#print axioms bound
end Palette
end Domino
