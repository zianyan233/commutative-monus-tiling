import Grid
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Extend a quadrant tiling by a common limiting shift. In the finite
case cut a periodic rectangle directly out of the two independent tails. -/
namespace Domino.Rules
open Filter
variable {I : Type} (r : Rules I)

private def shift (a : ℤ) (n : ℕ) : ℕ := (a + n).toNat

private lemma shifted (a : ℤ) : ∀ᶠ n in (hyperfilter ℕ).toFilter,
    shift (a+1) n = shift a n + 1 := by
  apply Eventually.filter_mono Nat.hyperfilter_le_atTop
  refine (eventually_ge_atTop (-a).toNat).mono ?_
  intro n hn
  unfold shift
  omega

/-- Choose the limiting tile at every position with the same ultrafilter.
Every finite list of chosen values occurs at a common sufficiently large shift. -/
theorem from_quadrant [Fintype I] {c : ℕ → ℕ → I} (h : r.Valid c c) : r.Plane := by
  let f (p : ℤ × ℤ) (n : ℕ) := c (shift p.1 n) (shift p.2 n)
  have atPos (p : ℤ × ℤ) : ∃ i, ∀ᶠ n in (hyperfilter ℕ).toFilter, f p n = i :=
    (Ultrafilter.eventually_exists_iff (P := fun i n => f p n = i)).mp
      (Eventually.of_forall fun n => ⟨f p n,rfl⟩)
  let t p := (atPos p).choose
  have ht (p) : ∀ᶠ n in (hyperfilter ℕ).toFilter, f p n = t p :=
    (atPos p).choose_spec
  refine ⟨t,?_,?_⟩
  · intro p
    obtain ⟨n,a,b,e⟩ := ((ht p).and ((ht (p+(1,0))).and (shifted p.1))).exists
    rw [← a,← b]
    simp only [f,Prod.fst_add,Prod.snd_add,add_zero,e]
    exact h.1 _ _
  · intro p
    obtain ⟨n,a,b,e⟩ := ((ht p).and ((ht (p+(0,1))).and (shifted p.2))).exists
    rw [← a,← b]
    simp only [f,Prod.fst_add,Prod.snd_add,add_zero,e]
    exact h.2 _ _

private lemma wrap {a k : ℕ} (f : ℕ → I)
    (p : ∀ i, f (a+i+(k+1)) = f (a+i)) (x : Fin (k+1)) :
    f (a+(x+1).val) = f (a+x.val+1) := by
  rw [Fin.val_add_one]
  split
  · next e =>
    subst x
    simpa only [Fin.val_last,add_zero,add_assoc] using (p 0).symm
  · rw [add_assoc]

/-- Horizontal and vertical periods and starting offsets need not coincide.
Widths or heights equal to one are allowed. -/
theorem from_periods {c : ℕ → ℕ → I} (h : r.Valid c c) (p : Tail c) : r.Torus := by
  obtain ⟨⟨a,k,E⟩,⟨b,l,N⟩⟩ := p
  refine ⟨k,l,fun q => c (a+q.1.val) (b+q.2.val),?_,?_⟩
  · rintro ⟨x,y⟩
    simp only [Prod.fst_add,Prod.snd_add,add_zero]
    have w := wrap (a:=a) (fun i => c i (b+y.val)) (fun i => E i (b+y.val)) x
    rw [w]
    exact h.1 _ _
  · rintro ⟨x,y⟩
    simp only [Prod.fst_add,Prod.snd_add,add_zero]
    have w := wrap (a:=b) (c (a+x.val)) (N (a+x.val)) y
    rw [w]
    exact h.2 _ _

#print axioms from_quadrant
#print axioms from_periods
end Domino.Rules
