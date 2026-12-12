import Shuttle
import Checks

/-! All tests preceding an oracle query are effective checks on numbered
tables. A query contains no tile, mask or other marked constant. -/
namespace Domino
open MonusDecision
universe u v w

abbrev Data (k : ℕ) := (t : Fin (k+1)) × Raw t.val

def Comm {n : ℕ} (t : Raw n) : Prop := ∀ x y : t.Cell, x*y=y*x
instance {n : ℕ} (t : Raw n) : Decidable (Comm t) := by unfold Comm; infer_instance

theorem numbered_comm {S : Type u} [CommSemiring S] {n : ℕ} (e : S ≃ Fin n) :
    Comm (Raw.encode e) := by
  intro x y
  apply (Raw.number e).symm.injective
  rw [Raw.den_mul,Raw.den_mul,mul_comm]

lemma Target.pull {S : Type v} [Semiring S] {R : Type w} [Semiring R]
    {q c : Prop} (f : R →+* S) (hf : Function.Injective f) (h : Target.{u,v} S q c) :
    Target.{u,w} R q c := by
  obtain ⟨C,sem,ord,nat,sub,ms,g,hc,hk,hg⟩ := h
  exact ⟨C,sem,ord,nat,sub,ms,g.comp f,hc,hk,hg.comp hf⟩

variable {I : Type} [Fintype I] (r : Rules I) (q c : Prop)

def Yes {k : ℕ} (d : Data k) : Prop :=
  ∃ _ : d.2.Laws, Comm d.2 ∧ Stamped r d.2.Cell ∧ Target.{u,0} d.2.Cell q c

theorem survey : Tileable r q ↔ ∃ d : Data (capBound (Fintype.card I)), Yes.{u} r q c d := by
  constructor
  · intro h
    obtain ⟨S,sem,ord,nat,ft,hsize,twice,m,t⟩ := forward.{u} r q c h
    let e := Fintype.equivFin S
    let law := Raw.encode_laws e twice
    exact ⟨⟨⟨Fintype.card S,Nat.lt_succ_of_le hsize⟩,Raw.encode e⟩,law,numbered_comm e,
      stamp_lift (Raw.renumber e) (Raw.number e).injective m,
      t.pull (Raw.interpret e) (Raw.number e).symm.injective⟩
  · rintro ⟨d,law,_,m,t⟩
    exact read_back r q c law.cap m t

/-- Aperiodicity of an external tiling system gives an infinite-only
finite source with the stronger choice of flags in *both* directions. -/
theorem separation (h : r.Plane) (k : ¬r.Torus) :
    ∃ d : Data (capBound (Fintype.card I)), ∃ _ : d.2.Laws, Comm d.2 ∧
      Target.{u,0} d.2.Cell False True ∧ ¬Target.{v,0} d.2.Cell True False := by
  obtain ⟨d,law,co,m,t⟩ := (survey.{u} r False True).mp ⟨fun _ => h,False.elim⟩
  refine ⟨d,law,co,t,fun b => ?_⟩
  exact k ((read_back r True False law.cap m b).2 trivial)

abbrev Oracle := (n : ℕ) → Raw n → Bool

def Correct (test : Oracle) : Prop :=
  ∀ (n : ℕ) (t : Raw n) [t.Laws], Comm t → (test n t = true ↔ Target.{u,0} t.Cell q c)

variable [DecidableEq I] (test : Oracle)

def ask {k : ℕ} (d : Data k) : Bool :=
  if _l : d.2.Laws then
    if Comm d.2 ∧ Stamped r d.2.Cell then test d.1.val d.2 else false
  else false

def scan (k : ℕ) : Bool := decide (∃ d : Data k, ask r test d=true)
def search : Bool := scan r test (capBound (Fintype.card I))

theorem query_correct (h : Correct.{u} q c test) {k : ℕ} (d : Data k) :
    ask r test d=true ↔ Yes.{u} r q c d := by
  unfold ask Yes
  by_cases law : d.2.Laws
  · rw [dif_pos law]
    constructor
    · split
      · next t => exact fun ok => ⟨law,t.1,t.2,(h _ _ t.1).mp ok⟩
      · simp
    · rintro ⟨_,co,t,yes⟩
      rw [if_pos (And.intro co t)]
      exact (h _ _ co).mpr yes
  · rw [dif_neg law]
    constructor
    · simp
    · rintro ⟨l,_⟩; exact (law l).elim

theorem search_correct (h : Correct.{u} q c test) :
    search r test=true ↔ Tileable r q := by
  unfold search scan
  rw [decide_eq_true_eq,survey.{u} r q c]
  exact exists_congr fun d => query_correct.{u} r q c test h d

theorem any_target (h : Correct.{u} False c test) :
    search r test=true ↔ r.Plane := by
  simpa only [Tileable,not_false_eq_true,true_implies,false_implies,and_true] using
    search_correct r False c test h

theorem finite_target (h : Correct.{u} True c test) :
    search r test=true ↔ r.Torus := by
  simpa [Tileable] using search_correct r True c test h

#print axioms numbered_comm
#print axioms survey
#print axioms separation
#print axioms query_correct
#print axioms search_correct
#print axioms any_target
#print axioms finite_target
end Domino
