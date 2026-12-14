import PortLaneState
import PortDeadlineHeap

/-! Six consecutive words per lane make heap entries nonaliasing.
The actual stable leaf order fixes which lane owns each record. -/
namespace PortLaneLayout
open Lean.Grind PortChart ParityCode PortDeadlineTree
open PortDeadlineHeap (leafLabel leaf_layer layout)
open PortDeadlineModel (HeapLayout)
open ParityPrice (Lex)
set_option linter.unusedSectionVars false

theorem label_injective (p : Nat) {r s : Route d} (h : leafLabel p r=leafLabel p s) : r=s := by
  induction r generalizing p with
  | here => cases s; rfl
  | left r ih =>
    cases s with
    | left s => exact congrArg Route.left (ih (p:=2*p) h)
    | right s =>
      have u := (leaf_layer (2*p) r).2
      have v := (leaf_layer (2*p+1) s).1
      change leafLabel (2*p) r=leafLabel (2*p+1) s at h
      omega
  | right r ih =>
    cases s with
    | left s =>
      have u := (leaf_layer (2*p) s).2
      have v := (leaf_layer (2*p+1) r).1
      change leafLabel (2*p+1) r=leafLabel (2*p) s at h
      omega
    | right s => exact congrArg Route.right (ih (p:=2*p+1) h)

def record (base : Nat) (r : Route d) := base+6*(leafLabel 1 r-2^d)

theorem record_injective (base : Nat) {r s : Route d} (h : record base r=record base s) : r=s := by
  have a := (leaf_layer 1 r).1
  have b := (leaf_layer 1 s).1
  simp only [Nat.one_mul] at a b
  apply label_injective 1
  unfold record at h
  omega

theorem interval (base : Nat) (r : Route d) :
    base≤record base r ∧ record base r+5<base+6*2^d := by
  have b := (leaf_layer 1 r).2
  change leafLabel 1 r<2*2^d at b
  unfold record
  omega

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P]

structure Geometry (l : HeapLayout d) (base : Nat) (x : Ctrl F P) : Prop where
  high : 100≤base
  slots : ∀ r, x.index (l.slot r)=0 ∨ x.index (l.slot r)=record base r
  valid : (l.state x).Valid

theorem at_cell (l : HeapLayout d) (x : Ctrl F P) (r : Route d) :
    (l.state x).at r=PortDeadlineMerge.cell x (l.slot r) := by
  induction r with
  | here => cases l; rfl
  | left r ih => cases l; exact ih _
  | right r ih => cases l; exact ih _

theorem cached (l : HeapLayout d) (x : Ctrl F P) (ok : (l.state x).Valid)
    (i : Nat) (mem : i∈l.cells) (notEmpty : x.index i≠0) :
    ∃ v, (l.state x).at v=some (PortDeadlineMerge.key x (x.index i),x.index i) := by
  have goal : PortDeadlineMerge.cell x i=some (PortDeadlineMerge.key x (x.index i),x.index i) := by
    simp [PortDeadlineMerge.cell,notEmpty]
  induction l with
  | leaf j =>
    have e : i=j := by simpa [HeapLayout.cells] using mem
    subst j
    exact ⟨.here,goal⟩
  | fork j a b ihA ihB =>
    simp only [HeapLayout.cells,List.mem_cons,List.mem_append] at mem
    rcases mem with root|ma|mb
    · apply (HeapLayout.state x (.fork j a b)).best_present ok
      rw [HeapLayout.state_best]
      exact root ▸ goal
    · obtain ⟨r,h⟩ := ihA ok.2.1 ma
      exact ⟨.left r,h⟩
    · obtain ⟨r,h⟩ := ihB ok.2.2 mb
      exact ⟨.right r,h⟩

theorem apart {l : HeapLayout d} {base : Nat} {x : Ctrl F P} (h : Geometry l base x)
    (r : Route d) (i : Nat) (mem : i∈l.cells) :
    PortLaneState.Away (record base r) (x.index i) := by
  by_cases e : x.index i=0
  · exact .inl e
  obtain ⟨v,z⟩ := cached l x h.valid i mem e
  rw [at_cell] at z
  have eq : x.index (l.slot v)=x.index i := by
    unfold PortDeadlineMerge.cell at z
    split at z
    · contradiction
    · exact congrArg Prod.snd (Option.some.inj z)
  have reg : x.index i=record base v := by
    obtain e | e := h.slots v
    · simp [PortDeadlineMerge.cell,e] at z
    · exact eq.symm.trans e
  right
  by_cases e : x.index i=record base r
  · exact .inl e
  refine .inr ⟨by rw [reg]; have := (interval base v).1; have hb := h.high; omega,?_,?_⟩
  · intro equal
    rw [reg] at equal
    unfold record at equal
    omega
  · intro equal
    rw [reg] at equal
    unfold record at equal
    omega

theorem unique {l : HeapLayout d} {base : Nat} {x : Ctrl F P} (h : Geometry l base x)
    (r s : Route d) (ne : s≠r) (w : Entry (Lex P)) (hw : (l.state x).at s=some w) :
    w.2≠record base r := by
  rw [at_cell] at hw
  obtain z | z := h.slots s
  · simp [PortDeadlineMerge.cell,z] at hw
  · have ptr : record base s≠0 := by have a := (interval base s).1; have b := h.high; omega
    simp only [PortDeadlineMerge.cell,z,ite_eq_right ptr,Option.some.injEq] at hw
    intro e
    exact ne (record_injective base ((congrArg Prod.snd hw).trans e))

theorem cell_tag {x : Ctrl F P} {i q : Nat} :
    PortDeadlineMerge.cell x i=none ∨
      (∃ v, PortDeadlineMerge.cell x i=some (v,q)) →
    x.index i=0 ∨ x.index i=q := by
  intro h
  by_cases z : x.index i=0
  · exact .inl z
  · right
    simp only [PortDeadlineMerge.cell,ite_eq_right z,reduceCtorEq,false_or,Option.some.injEq] at h
    obtain ⟨v,m⟩ := h
    exact congrArg Prod.snd m

theorem slots_stable {l : HeapLayout d} {base : Nat} {x y : Ctrl F P} (h : Geometry l base x)
    (r : Route d) (a : Option (Lex P))
    (step : l.state y=((l.state x).set r (a.map (fun v => (v,record base r)))).1) :
    Geometry l base y := by
  refine ⟨h.high,?_,step ▸ ((l.state x).set_valid r _ h.valid)⟩
  intro q
  have atq : (l.state y).at q=(if r=q then a.map (fun v => (v,record base r)) else (l.state x).at q) := by
    rw [step,Tree.set_at]
  rw [at_cell,at_cell] at atq
  apply cell_tag
  by_cases same : r=q
  · subst q
    rw [ite_eq_left rfl] at atq
    cases a with
    | none => exact .inl atq
    | some v => exact .inr ⟨v,atq⟩
  · rw [ite_eq_right same] at atq
    obtain z | z := h.slots q
    · exact .inl (by simpa [PortDeadlineMerge.cell,z] using atq)
    · by_cases e : record base q=0
      · exact .inl (by simpa [PortDeadlineMerge.cell,z,e] using atq)
      · exact .inr ⟨PortDeadlineMerge.key x (record base q),
          by simpa [PortDeadlineMerge.cell,z,e] using atq⟩

#print axioms slots_stable
#print axioms apart
#print axioms unique
end PortLaneLayout
