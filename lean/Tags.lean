import Convolution

/-! Two disjoint additive bases modulo 13. A positive band and the
opposite negative band never sum to the distinguished tag 0. -/
namespace Domino.Bands
open MonusDecision
open scoped Classical
noncomputable section

abbrev Tag := Fin 13
def first (c : Tag) : Bool := c=1 || c=2 || c=4 || c=5 || c=6 || c=7

/-- Sign true means +; side true means A. -/
def band (s r : Bool) (t : Tag) : Bool :=
  (t != 0) && (first (if s then t else -t) == r)

theorem full : ∀ s r u : Bool, ∀ c : Tag, ∃ t : Tag,
    band s r t ∧ band s u (c-t) := by decide

theorem opposite : ∀ (r : Bool) (t : Tag), band true r t → band false (!r) (-t) = false := by
  decide

theorem origin : ∀ s r : Bool, band s r 0 = false := by decide
theorem spread : ∀ t : Tag, t≠0 → band false false t ∨ band false true t := by decide

variable {G : Type*} [AddCommGroup G]
abbrev K (G : Type*) := Conv (G × Tag)
def fog : K G := ⟨fun _ => Digit.hi⟩
def N (s r : Bool) : K G := ⟨fun z => if band s r z.2 then Digit.hi else 0⟩
def M (e : G) (r : Bool) : K G := Conv.delta (-e,0) + N true r
def thick (s : Bool) (x : K G) : Prop :=
  ∃ r : Bool, ∀ z : G × Tag, band s r z.2 → x.val z = Digit.hi

omit [AddCommGroup G] in
lemma thick_N (s r : Bool) : thick s (N s r : K G) :=
  ⟨r,by intro z h; simp [N,h]⟩

lemma thick_M (e : G) (r : Bool) : thick true (M e r) :=
  ⟨r,by intro z h; simp [M,N,h]⟩

theorem sat {x y : K G} {s : Bool} (h : thick s x) (k : thick s y) : x*y=fog := by
  obtain ⟨r,a⟩ := h
  obtain ⟨u,b⟩ := k
  apply Conv.ext; intro z
  obtain ⟨t,l,m⟩ := full s r u z.2
  exact Conv.product_hi x y z (0,t) (a _ l) (b _ m)

theorem sat_fog {x : K G} {s : Bool} (h : thick s x) : fog*x=fog :=
  sat ⟨true,fun _ _ => rfl⟩ h

theorem self_fog : (fog : K G)*fog=fog :=
  sat (s:=true) ⟨true,fun _ _ => rfl⟩ ⟨true,fun _ _ => rfl⟩

def T : K G := N false false + N false true
omit [AddCommGroup G] in
theorem cover (z : G × Tag) (h : z.2≠0) : T.val z = Digit.hi := by
  rcases spread z.2 h with b|b <;> simp [T,N,b]

omit [AddCommGroup G] in
@[simp] theorem home (g : G) : T.val (g,0) = 0 := by simp [T,N,origin]

omit [AddCommGroup G] in
theorem masked {x y : K G} (h : ∀ g, x.val (g,0) = y.val (g,0)) :
    T+x=T+y := by
  apply Conv.ext
  rintro ⟨g,t⟩
  by_cases e : t=0
  · subst t; simp [h]
  · simp [cover (g,t) e]

omit [AddCommGroup G] in
theorem absorbs {x : K G} (h : ∀ g, x.val (g,0) = 0) : T + x = T :=
  (masked (x:=x) (y:=0) h).trans (add_zero _)

omit [AddCommGroup G] in
theorem idempotent : (T : K G)+T=T := absorbs home

theorem N_block (r : Bool) (g : G) : (N true r * N false (!r) : K G).val (g,0) = 0 := by
  rw [Conv.prod,Digit.zero_iff]
  intro z
  by_cases h : band true r z.2
  · simp [N,opposite r z.2 h]
  · simp [N,h]

theorem M_block (e : G) (r : Bool) (g : G) :
    (M e r * N false (!r)).val (g,0) = 0 := by
  rw [M,add_mul,Conv.add,Conv.translate,N_block]
  simp [N,origin]

theorem delta_read (e g : G) (x : K G) :
    (Conv.delta (-e,0) * x).val (g,0) = x.val (g+e,0) := by
  rw [Conv.translate]
  simp [Prod.mk_sub_mk]

end
#print axioms full
#print axioms opposite
#print axioms sat
#print axioms masked
#print axioms M_block
end Domino.Bands
