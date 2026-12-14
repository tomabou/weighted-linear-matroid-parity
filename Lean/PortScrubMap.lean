import PortScrubPaint

/-! Link a roster and its permanent owner records to raw dependency
metadata. All permanent words outside the directory are untouched. -/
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

structure Surround (N T : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀ i,i<10 ∨ 36<i → i<T ∨ T+6*N≤i ∧ (i<workBase T N ∨ stop (workBase T N) N≤i) →
    y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Surround.trans (h : Surround N T x y) (j : Surround N T y z) : Surround N T x z :=
  ⟨fun i lo hi=>(j.keep i lo hi).trans (h.keep i lo hi),j.field.trans h.field,
    j.val.trans h.val,j.res.trans h.res⟩

theorem Surround.ofLow (h : Untouched x y 10 36) : Surround N T x y :=
  ⟨fun i lo _=>h.same i lo,h.field,h.val,h.res⟩

structure Map (N T M : Nat) (x : Ctrl F P) (f : Frontline F P) : Prop where
  bounded : ∀ i,i<N→f.desk.s.g.block i<N
  slotAt : ∀ i,i<N→x.index (slot T i)=owner T N (f.desk.s.g.block i)
  ownerAt : PortArm.Links T N x f.desk.s
  signedAt : ∀ k,k<N→x.index (owner T N k)=encode (f.mark k)
  loc : ∀ i,i<N→x.index (slot T i+1)=cell M i
  name : ∀ i,i<N→x.index (cell M i+1)=i
  tone : ∀ i,i<N→x.index (cell M i+3)=side f i

variable {s : ForestLine.Executable.Book P}

theorem Marks.frame (h : Marks N T A N x y) : Surround N T x y := by
  refine ⟨?_,h.field,h.val,h.res⟩
  intro i low zone
  refine h.keep _ low ?_ ?_
  · intro j hj
    unfold slot owner;omega
  unfold workBase stop cell at *
  omega

theorem Marks.directory (h : Marks N T A N x y) (lo : 64≤T)
    (dir : Directory T N x s) :
    (∀ i,i<N→y.index (slot T i)=owner T N (s.g.block i)) ∧ PortArm.Links T N y s := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    refine (h.keep _ ?_ ?_ ?_).trans (dir.slots.addr i hi)
    · unfold slot;omega
    · intro j hj;unfold slot owner;omega
    unfold slot workBase;omega
  · intro i hi
    refine (h.keep _ ?_ ?_ ?_).trans (dir.links.prev i hi)
    · unfold owner;omega
    · intro j hj;unfold slot owner;omega
    unfold owner workBase;omega
  · intro i hi
    refine (h.keep _ ?_ ?_ ?_).trans (dir.links.gate i hi)
    · unfold owner;omega
    · intro j hj;unfold slot owner;omega
    unfold owner workBase;omega
  intro i hi
  refine (h.keep _ ?_ ?_ ?_).trans (dir.links.name i hi)
  · unfold owner;omega
  · intro j hj;unfold slot owner;omega
  unfold owner workBase;omega
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem Marks.read (h : Marks N T A N x y) (lo : 64≤T)
    (ready : Station sc u f h₀)
    (dir : Directory T N x f.desk.s) (sign : Tagged T N x f.mark)
    (showing : Shows N r false f.desk.shelf.rows f.desk.shelf.cols)
    (img : ∀ i,i<N→x.index (A+i)=(r i).code)
    (words : ∀ i,i∈f.desk.shelf.axes→x.index (roles T N+i)=PortClockShift.code (f.desk.s.g.role i)) :
    Map N T (workBase T N) y f := by
  obtain ⟨nodes,links⟩ := h.directory lo dir
  refine ⟨dir.slots.bounded,nodes,links,fun i hi=>(h.sign i hi).trans (sign i hi),
    h.addr,h.name,?_⟩
  intro i hi
  rw [h.tint i hi,img i hi]
  exact rawColor ready showing i hi _ (words i)

#print axioms Surround.trans
#print axioms Surround.ofLow
#print axioms Marks.frame
#print axioms Marks.directory
#print axioms Marks.read

end PortScrub
