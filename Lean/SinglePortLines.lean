import SinglePortOldSlots

/-! Derive the ordinary endpoint formula on all real labels in a touched
parent. The path-line hypothesis is not supplied by the caller: it follows
from the actual successful collision's AP1 and the absence of split pairs.
The real coordinates are those of ParityCode.Input, including its padding. -/
namespace SinglePortLines
open Lean.Grind ParityCode ParityBud ParityBridge ParityCollision
  ParityInvariantRequest ParityInvariantWitness ParityInvariantCuts
  ParityDefect ParitySource SinglePortOldSlots
variable {F P Q : Type} [Field F] [DecidableEq F]
  [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  {u : Input F P} {B B' : List Nat} {z : Collision u B B' Q}
  {J : Nat}

abbrev Line (z : Collision u B B' Q) (J : Nat) :=
  {e : Nat × Nat // e ∈ lines u ∧ z.dual.S J e.1 = true}

def orig (x : Endpt (Line z J)) : Nat :=
  if x.2 then x.1.val.1 else x.1.val.2

def path (z : Collision u B B' Q) (J : Nat) : Endpt (Line z J) → Bool :=
  mask (pivot z) ∘ orig

def chosen (v : Endpt (Line z J)) : Nat := orig (anchor (path z J) v)

def Normal (z : Collision u B B' Q) (J : Nat) :=
  ∀ e ∈ lines u, z.dual.S J e.1 = true → single B e = false

omit [Field F] [DecidableEq F] in
theorem numbered (u : Input F P) (e : Nat × Nat) (h : e ∈ lines u) :
    ∃ i, e = pair i := by
  rcases List.mem_append.mp h with h|h <;> obtain ⟨i,_,rfl⟩ := List.mem_map.mp h <;>
    exact ⟨i,rfl⟩

theorem inject {x y : Endpt (Line z J)} (h : orig x = orig y) : x = y := by
  rcases x with ⟨⟨i,hi⟩,a⟩
  rcases y with ⟨⟨j,hj⟩,b⟩
  obtain ⟨k,rfl⟩ := numbered u i hi.1
  obtain ⟨l,rfl⟩ := numbered u j hj.1
  cases a <;> cases b <;> simp [orig,pair] at h ⊢ <;> omega

theorem real (x : Endpt (Line z J)) : orig x ∈ B++z.N := by
  apply z.allReal
  refine ParityTight.ends_iff.mpr ⟨x.1.val,x.1.property.1,?_⟩
  unfold orig
  split <;> simp

theorem internal (c : Shape z) (hj : J ∈ z.new) (x : Endpt (Line z J)) :
    z.dual.S J (orig x) = true := by
  have h := x.1.property
  have same := whole (c.cut _ ((z.slots.select J).mp hj).1) h.1
  unfold orig
  split
  · exact h.2
  exact same.symm.trans h.2

theorem pathOnReal {i : Nat} (a : i ∈ B++z.N) :
    i ∈ pivot z ↔ i ∈ z.R++z.Z := by
  have d := noRealDummy z a
  have t := (List.nodup_append.mp (layout z).nd).2.2 i
    (List.mem_append_left _ (List.mem_append_left _ a)) i
  have new : i ∉ ParityInvariantPost.C' z++ParityInvariantPost.T z := fun h => t h rfl
  simp only [pivot,r,c,dummy,deleted,List.mem_append] at d new ⊢
  grind only

omit [Field F] [DecidableEq F] in
theorem notSplit {a : Nat × Nat} {S : List Nat}
    (ap : AP1 B S (lines u)) (ha : a ∈ lines u) (old : single B a = false) :
    single S a = false := by
  obtain ⟨x,y,_,eq,hx,hy⟩ := ap
  cases h : single S a
  · rfl
  have t := List.mem_filter.mpr (And.intro ha h)
  rw [eq] at t
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  grind

theorem allFull (n : Normal z J) (ap : AP1 B (z.R++z.Z) (lines u))
    (i : Line z J) : full (path z J) i := by
  have a := i.property
  have b := notSplit ap a.1 (n _ a.1 a.2)
  have l := pathOnReal (real (z:=z) (J:=J) (i,true))
  have r := pathOnReal (real (z:=z) (J:=J) (i,false))
  simp only [full,path,Function.comp_apply,mask,l,r]
  simp only [single] at b
  change decide (i.val.1 ∈ z.R++z.Z) = decide (i.val.2 ∈ z.R++z.Z)
  simpa using b

/-- The enlarged pivot includes every newly reserved dummy. Upon projection
to real old names these do not affect which endpoint must be removed. -/
theorem anchored (x : Endpt (Line z J)) :
    chosen x = if orig x ∈ z.R++z.Z then orig (other x) else orig x := by
  simp [chosen,anchor,path,mask,pathOnReal (real x)]
  split <;> rfl

#print axioms numbered
#print axioms inject
#print axioms real
#print axioms internal
#print axioms pathOnReal
#print axioms notSplit
#print axioms allFull
#print axioms anchored
end SinglePortLines
