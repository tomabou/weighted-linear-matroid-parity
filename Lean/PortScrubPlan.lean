import PortScrubOrder

/-! Recover the whole abstract dependency graph from active labels.
The orientation of a marked gate is opposite its true predecessor;
no inverse map from a donor name to an address is required. -/
namespace PortScrub
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Exit.Sweeper (Cue Plays stage deck card order lane Within)
open PortChart.Exit.Sweeper.Driver (words tag program price)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {a b e : Cue} {cs ds es ls rs ps qs : List Cue} {D : Nat→Nat}
  {N T M B A n R i j k l p q : Nat} {f : Frontline F P}
open PortArm (owner slot pointer Directory)
open PortArm.Donor (Tagged)
open PortRoster (Roster Encoded Shows Slot)
open PortRoster.Stem (encode)
open PortChart.Exit (Station Books)
open PortScanArena (mark Arena)
open PortChart.Exit.Sweeper (scheduling stageEq deckSize axisCol)
open PortChart.Replay (hop jumped hopRun Untouched)
variable {r : Roster} {h₀ : Books P} {L : Nat}
variable {xs : List Nat}

def shade (row : Bool) := if row then 0 else 2
def side (f : Frontline F P) (i : Nat) :=
  if f.desk.s.g.role i=.plus then shade (f.desk.s.g.pos i) else 1

def color (roster role : Nat) :=
  if role=1 then if roster=0 then 1 else if roster=1 then 0 else if roster=3 then 0 else 2
  else 1

def edge (side prev tagged gate ptr parent : Nat) :=
  if side=1 then 0 else if prev=0 then 0 else
    if tagged=gate+1 then if side=parent then 0 else ptr
    else 0

def address (f : Frontline F P) (M i : Nat) :=
  match stage f i with
  | none=>0
  | some p=>cell M p

theorem listed (here : i∈xs) (ok : stage f i=some j) : card f i j∈deck f xs := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil here)
  | cons a xs ih =>
    rw [deck]
    rcases List.mem_cons.mp here with rfl|m
    · rw [ok];exact List.mem_cons_self
    cases stage f a
    · exact ih m
    exact List.mem_cons_of_mem _ (ih m)

theorem tagSide (h : a∈deck f xs) : side f a.target=tag a := by
  obtain ⟨eq,ready⟩ := PortCue.cardMem h
  obtain ⟨ok,same⟩ := stageEq.mp ready
  have c : a.column=axisCol f a.target := congrArg Cue.column eq
  simp only [side,ok.1,ite_true,same,tag,c,axisCol,shade]
  cases f.desk.s.g.pos (f.desk.s.entry a.target) <;> rfl

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

theorem inputDAG (h : Station sc u f h₀) (hi : Within N f) :
    DAG N (lane f) (deck f (order f)) := by
  have v := h.armed.ready.live
  have enough := PortLedger.placed (xs:=f.desk.shelf.axes) (ys:=List.range N)
    ⟨v.sparse.1,fun j m=>List.mem_range.mpr (hi j m)⟩
  rw [List.length_range] at enough
  have facts := PortCue.facts h
  refine ⟨Nat.le_trans (deckSize f _) (by rw [(scheduling f).2.length_eq];exact enough),
    ?_,facts.unique,facts.up⟩
  intro e m
  obtain ⟨eq,ready⟩ := PortCue.cardMem m
  obtain ⟨⟨pos,prev,_⟩,_⟩ := stageEq.mp ready
  have gate : e.donor=f.desk.s.entry e.target := congrArg Cue.donor eq
  have a := (v.receives pos prev).1.1
  exact ⟨by rw [gate];exact hi _ a,hi _ (v.live (v.book.parent _ _ pos prev).1),
    hi _ (v.live pos)⟩

theorem rawColor (h : Station sc u f h₀)
    (showing : Shows N r false f.desk.shelf.rows f.desk.shelf.cols)
    (i : Nat) (hi : i<N) (word : Nat)
    (roles : i∈f.desk.shelf.axes→word=PortClockShift.code (f.desk.s.g.role i)) :
    color (r i).code word=side f i := by
  have ready := h.armed.ready
  have put := showing.rows i hi
  have sec := showing.cols i hi
  by_cases present : i∈f.desk.shelf.axes
  · rw [roles present]
    rcases List.mem_append.mp present with row|col
    · have a := put.mpr row
      rw [side,ready.side.1 i row]
      cases tag : r i <;> rw [tag] at a <;> try contradiction
      all_goals cases f.desk.s.g.role i <;> rfl
    have a := sec.mpr col
    rw [side,ready.side.2 i col]
    cases tag : r i <;> rw [tag] at a <;> try contradiction
    all_goals cases f.desk.s.g.role i <;> rfl
  have off : r i=.off := by
    have no : ¬(r i).rows false=true := fun w=>present (List.mem_append.mpr (.inl (put.mp w)))
    have none : ¬(r i).cols false=true := fun w=>present (List.mem_append.mpr (.inr (sec.mp w)))
    cases tag : r i <;> rw [tag] at no none <;> first | rfl | exact False.elim (no rfl) | exact False.elim (none rfl)
  have neg : f.desk.s.g.role i≠.plus := fun e=>present (ready.live.live e)
  simp [side,neg,off,color,Slot.code]

theorem counter (h : Station sc u f h₀)
    (pos : f.desk.s.g.role i=.plus) (prev : f.desk.s.prev (f.desk.s.g.block i)=some j) :
    f.desk.s.g.pos j=(!f.desk.s.g.pos (f.desk.s.entry i)) := by
  have a := h.armed.ready
  have v := a.live
  have link := v.links i j pos prev
  rcases link with nz|nz
  · have z := v.sparse.2 _ _ nz
    rw [a.side.1 _ z.1]
    change true=(!f.desk.s.g.pos (f.desk.s.gate (f.desk.s.g.block i)))
    rw [a.side.2 _ z.2];rfl
  have z := v.sparse.2 _ _ nz
  rw [a.side.2 _ z.2]
  change false=(!f.desk.s.g.pos (f.desk.s.gate (f.desk.s.g.block i)))
  rw [a.side.1 _ z.1];rfl

theorem rawEdge (h : Station sc u f h₀) (lo : 0<T)
    (p : ∀ j, f.desk.s.g.role i=.plus→f.desk.s.prev (f.desk.s.g.block i)=some j→
      k=cell M j ∧ q=side f j) :
    edge (side f i) (pointer T (f.desk.s.prev (f.desk.s.g.block i)))
      (encode (f.mark (f.desk.s.g.block i))) (f.desk.s.entry i) k q=address f M i := by
  by_cases pos : f.desk.s.g.role i=.plus
  · cases prev : f.desk.s.prev (f.desk.s.g.block i) with
    | none => simp [edge,pointer,address,stage,prev]
    | some j =>
      have plus := (h.armed.ready.live.book.parent _ _ pos prev).1
      obtain ⟨rfl,rfl⟩ := p j pos prev
      have opposite := counter h pos prev
      have test : (encode (f.mark (f.desk.s.g.block i))=f.desk.s.entry i+1) ↔
          f.mark (f.desk.s.g.block i)=some (f.desk.s.entry i) := by
        cases f.mark (f.desk.s.g.block i) <;> simp [encode]
      have ne : pointer T (some j)≠0 := by rw [pointer];unfold slot;omega
      simp only [edge,ite_eq_right ne,side,ite_eq_left plus,opposite,test,address,stage,prev,
        pos]
      cases f.desk.s.g.pos i <;> cases f.desk.s.g.pos (f.desk.s.entry i) <;>
        by_cases e : f.mark (f.desk.s.g.block i)=some (f.desk.s.entry i) <;> simp [e,shade]
  simp only [edge,side,ite_eq_right pos,ite_true,address,stage]
  cases f.desk.s.prev (f.desk.s.g.block i) <;> simp [pos]

#print axioms listed
#print axioms tagSide
#print axioms inputDAG
#print axioms rawColor
#print axioms counter
#print axioms rawEdge

end PortScrub
