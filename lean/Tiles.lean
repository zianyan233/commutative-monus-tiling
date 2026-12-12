import Tags
import Stencil

/-! A tiling gives a marked family in the commutative convolution
semiring. The markings see exactly one non-saturated tag. -/
namespace Domino.Bands
open MonusDecision
open scoped Classical
noncomputable section

variable {G : Type*} {I : Type} [AddCommGroup G] [Fintype I]
variable (r : Rules I) (F : G → I) (v : Bool → G)

def tile (i : I) : K G :=
  ⟨fun z => if z.2=0 ∧ F z.1=i then 1 else 0⟩
def P (i : I) : K G := N false false + tile F i

omit [AddCommGroup G] [Fintype I] in
theorem P_thick (i : I) : thick false (P F i) :=
  ⟨false,by intro z h; simp [P,N,h]⟩

omit [AddCommGroup G] [Fintype I] in
theorem at_origin (i : I) (g : G) :
    (P F i).val (g,0) = if F g=i then 1 else 0 := by simp [P,N,origin,tile]

omit [AddCommGroup G] [Fintype I] in
theorem selected (g : G) (s : Finset I) (h : F g ∈ s) : (∑ i ∈ s, P F i).val (g,0) = 1 := by
  rw [Conv.eval_sum,Finset.sum_eq_single (F g)]
  · simp [at_origin]
  · intro j _ e; simp [at_origin,Ne.symm e]
  · exact fun hh => (hh h).elim

omit [Fintype I] in
theorem N_tile (i : I) (g : G) : (N true true * tile F i).val (g,0) = 0 := by
  rw [Conv.prod,Digit.zero_iff]
  intro z
  by_cases h : z.2=0
  · simp [N,origin,h]
  · simp [tile,h]

omit [Fintype I] in
theorem N_P (i : I) (g : G) : (N true true * P F i).val (g,0) = 0 := by
  rw [P,mul_add,Conv.add,N_tile,add_zero]
  exact N_block true g

omit [Fintype I] in
theorem read (i : I) (g e : G) :
    (M e true * P F i).val (g,0) = (P F i).val (g+e,0) := by
  rw [M,add_mul,Conv.add,delta_read,N_P,add_zero]

omit [AddCommGroup G] in
theorem one_tile (g : G) : (∑ i, P F i).val (g,0)=1 :=
  selected F g _ (Finset.mem_univ _)

omit [Fintype I] in
theorem act_eq (d : Bool) (a b : K G) : act d a b = a*b := by
  cases d <;> simp [act,mul_comm]

theorem stamps (legal : ∀ d g, r.go d (F g) (F (g+v d))) :
    test r (P F) (N false false) (N false true) (N true true) (N true false)
      (fun d => M (v d) true) (fun d => M (v d) false) := by
  let W := ∑ i, P F i
  have one : W.val (0,0) = 1 := one_tile F 0
  have bright : (T+W).val (0,0)=1 := by rw [Conv.add,home,zero_add,one]
  refine ⟨idempotent,?_,fun d => ⟨?_,?_,?_,?_,?_,?_⟩⟩
  · intro twice
    have k : ((T+W)+(T+W)).val (0,0)=(T+W).val (0,0) := congrArg (fun a : K G => a.val (0,0)) twice
    rw [Conv.add,bright] at k
    exact (by decide : (1:Digit)+1≠1) k
  · unfold M; rw [add_right_comm]
  · rw [act_eq]
    apply masked; intro g
    rw [Finset.mul_sum,Conv.eval_sum,Conv.eval_sum]
    simp only [read]
    exact (Conv.eval_sum _ _ _).symm.trans ((one_tile F _).trans
      ((one_tile F _).symm.trans (Conv.eval_sum _ _ _)))
  · rw [act_eq]
    apply absorbs; intro g
    rw [Finset.mul_sum,Conv.eval_sum]
    simp only [N_P,Finset.sum_const_zero]
  · rw [act_eq]
    exact absorbs (M_block (v d) true)
  · rw [act_eq]
    exact absorbs (M_block (v d) false)
  · intro i
    rw [act_eq]
    apply Conv.ext
    rintro ⟨g,t⟩
    change (T + _ + _).val (g,t) = (T + _).val (g,t)
    by_cases h : t=0
    · subst t
      by_cases h' : F (g+v d)=i
      · subst i
        have ok := selected F g (back r d (F (g+v d)))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,legal d g⟩)
        simp only [Conv.add,home,zero_add,ok,read,at_origin,if_true]
        decide
      · simp [read,at_origin,h']
    · simp [cover (g,t) h]

end
#print axioms selected
#print axioms N_P
#print axioms read
#print axioms stamps
end Domino.Bands
