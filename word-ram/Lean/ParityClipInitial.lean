import ParityClipRay
import ParityGrowthEvent

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The measured second dial is defined for every miss in any legal
single-line search after the first dual event. The settings, vertex
directions, cut directions and caps are all constructed here. -/
namespace ParityClipInitial
open Lean.Grind ParityCode ParityPrice ParityGuard ParityGrowth ParityGrowthRun
  ParityPriceEvent ParityGrowthEvent ParityCollision ParityBud ParityDefect
  ParityPriceMotion ParityDial ParityClipRay
variable {F P : Type} (u : Input F P) [Field F] [DecidableEq F]
  (t : ParityInit.Table Nat F) (s : State)

def vel (i : Nat) := (frame u t.B (fun _ => 0) s).role i

def dir (i : Nat) := if i/2 ∈ cuts u t then Role.idle else vel u t s i

def config {Q : Type} : Settings Q where
  ds := []
  zs := []
  us := cuts u t
  t := pair
  caps := []
  buds := []
  velocity := vel u t s
  fee := fun _ => 1
  other := []

theorem moving (i : Nat) (e : i/2 ∈ cuts u t) : vel u t s i = .plus := by
  obtain ⟨b,a⟩ := enabled u t _ e
  have mem : i/2 ∈ ids u := List.mem_range.mpr b
  simp [vel,frame,mem,source,a]

theorem active_cut (cs : List Nat) (nd : cs.Nodup) (i : Nat) :
    active S (fun _ => .minus) cs i =
      if i/2 ∈ cs then [Role.minus] else [] := by
  induction cs with
  | nil => simp [active]
  | cons k cs ih =>
    obtain ⟨off,h⟩ := List.nodup_cons.mp nd
    by_cases e : i/2 = k
    · subst k
      have w := ih h
      rw [if_neg off] at w
      simp [active,S] at w ⊢
      exact w
    · have w := ih h
      simp [active,S,e] at w ⊢
      exact w

theorem direction (i : Nat) :
    Speed S (cuts u t) (fun _ => .minus) (dir u t s) (vel u t s) i := by
  unfold Speed
  rw [active_cut _ (nodup u t)]
  by_cases h : i/2 ∈ cuts u t
  · exact .inr ⟨.minus,if_pos h,if_pos h,moving u t s i h⟩
  · exact .inl ⟨if_neg h,(if_neg h).symm⟩

theorem source_dir {e : Nat × Nat} (he : e ∈ lines u) (src : single t.B e = true)
    (i : Nat) (hi : i = e.1 ∨ i = e.2) :
    dir u t s i = if ((cuts u t).filter (fun k => S k e.1)).isEmpty then .plus else .idle := by
  have eq : i/2 = e.1/2 := by
    rcases hi with rfl|rfl
    · rfl
    · exact (real u he).symm
  obtain ⟨f,l⟩ := circ u he
  have mem : e.1/2 ∈ ids u := List.mem_range.mpr l
  simp only [dir,vel,frame,eq,mem,source,f,src,missing,↓reduceIte]
  split <;> grind

theorem balanced {Q : Type} {h : Nat → Q} {G : ParityBR.Graph Nat}
    (a : Law u t.B h G s)
    {e : Nat × Nat} (he : e ∈ lines u) (src : single t.B e = false) :
    rate (dir u t s e.1) + rate (dir u t s e.2) = 0 := by
  obtain ⟨k,hk,rfl⟩ := ParityPriceDigits.paired u _ he
  have x : 2*k/2 = k := by omega
  have y : (2*k+1)/2 = k := by omega
  have mem : k ∈ ids u := List.mem_range.mpr hk
  have off : k ∉ cuts u t := fun h => by rw [(enabled u t k h).2] at src; contradiction
  unfold pair at src
  simp only [dir,pair,x,y,if_neg off,vel,frame,mem,source,src,↓reduceIte]
  cases l : s.parent k with
  | none => simp [rate]
  | some z =>
    have eq := (a.ok k z l).2.2.1
    by_cases gate : 2*k = s.gate k
    · simp [gate,rate]
    · have other : 2*k+1 = s.gate k := by omega
      simp [gate,other,rate]

variable [IntModule P] [LE P] [DecidableLE P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  (sc : Scalars P) {t s} {δ : Lex P} (e : Event u sc t δ)
  (val : Valid u sc t) (a : legal u sc t δ s)

include val in
omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem self_cut {i j : Nat} (nz : t.M i j ≠ 0) (eq : i/2 = j/2) :
    i/2 ∈ cuts u t := by
  obtain ⟨x,y,n⟩ := ParityPriceEvent.split u sc val _ _ nz
  have hi : i ∈ ends (lines u) := val.part.mem_iff.mpr (List.mem_append_left _ x)
  apply self u t i j nz n eq
  apply (ParityPriceDigits.active u).mpr
  refine ⟨ParityPriceDigits.axis u i hi,?_⟩
  rcases (show pair (i/2) = (i,j) ∨ pair (i/2) = (j,i) by
    simp only [pair,Prod.mk.injEq]; omega) with l|l <;> simp [l,single,x,y]

include val in
theorem signs :
    Signs u (panel u sc e s a) (config u t s) (dir u t s) (fun _ => .minus) := by
  have good := valid u sc e val s a
  constructor
  · rfl
  · rfl
  · simp [panel,widen,dual,config]
  · simp [config]
  · simp [config,ParityLocalPivot.ordered]
  · intro k _ m hm
    change S k m.1 = S k m.2
    rw [S,S,real u hm]
  · exact .nil
  · simp [config]
  · simp [config]
  · simp [config]
  · intro k _
    exact sparse u t.B k
  · intro m _ _
    exact separate _ (nodup u t) m.1
  · simp [config]
  · simp [config]
  · simp [config]
  · intro _ _; rfl
  · exact fun _ he => balanced u t s a he
  · exact fun _ he src i hi => source_dir u t s he src i hi
  · rfl
  · simp [config]
  · exact direction u t s
  · intro i j nz eq
    change i/2 = j/2 at eq
    have cut := self_cut u sc val nz eq
    refine .inr ⟨by simp [dir,←eq,cut,rate],?_⟩
    intro k _ ne
    exact False.elim (ne (show S k i = S k j by rw [S,S,eq]))
  · constructor
    · intro i hi
      change decide (i ∈ t.B) = true
      exact _root_.decide_eq_true (by simpa [ParityExplore.X,panel] using hi)
    · intro j hj
      change decide (j ∈ t.B) = false
      apply _root_.decide_eq_false
      exact fun m => ParityExplore.dis good _ (List.mem_append_left _ m) hj
  · intro i j nz _
    obtain ⟨x,y⟩ := good.support _ _ nz
    constructor
    · exact good.part.mem_iff.mpr (List.mem_append_left _
        (show i ∈ (panel u sc e s a).B by simpa [ParityExplore.X,panel] using x))
    · exact good.part.mem_iff.mpr (List.mem_append_right _
        (show j ∈ (panel u sc e s a).N by simpa [ParityExplore.Y,panel] using y))
  · intro _ _; rfl
  · intro y inpts _
    simpa [ParityExplore.axis,ParityExplore.X,ParityExplore.Y,panel]
      using val.part.mem_iff.mp (show y ∈ ends (lines u) from inpts)
  · simp [config]
  · simp [config]
  · simp [config]
  · simp [config]

variable [DecidableEq P]

theorem second (even : u.m % 2 = 0) (pos : 0 < defect t.B (lines u))
    (miss : ParityExplore.meet (panel u sc e s a) = none)
    (noneLeft : ParityExplore.discover (panel u sc e s a) = none) :
    ∃ x, delta (panel u sc e s a) (config u t s) (scalars sc) = some x ∧
      Fired (setup (valid u sc e val s a) (signs u sc e val a)) x :=
  fire (scalars sc) even (valid u sc e val s a) val.basis pos miss noneLeft (signs u sc e val a)

#print axioms moving
#print axioms active_cut
#print axioms direction
#print axioms source_dir
#print axioms balanced
#print axioms self_cut
#print axioms signs
#print axioms second
end ParityClipInitial
