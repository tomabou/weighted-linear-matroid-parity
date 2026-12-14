import PortRoleEligibility

/-! Numeric role decoder for the actual forward fork. Wild inactive words do
not matter even when a new tip or bud was not an old axis. -/
namespace PortRole
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortScanArena (Arena Protected mark)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending awakening)
open BoardCalendar (Log History)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive wakeAt)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n R : Nat} {xs : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}
open PortClockShift (code)
open ForestLine.Executable (Book Cutout Fork Shelf)
open PortChart.Exit (OpenPhase)
open PortArm (pointer slot owner)
variable {c : Cutout} {T B N m b a g : Nat}

def visible (old prev gate label : Nat) :=
  if old=1 then 1 else if prev=0 then 0 else if gate=label then 1 else 0

def changed (old active prev gate parent mouth label : Nat) :=
  if active=0 then old else if parent=0 then visible old prev gate label
  else if label=mouth then 0 else visible old prev gate label

def recode (old active prev gate parent mouth label tip bud : Nat) :=
  if label=tip then 0 else if label=bud then 0 else
  changed old active prev gate parent mouth label

def computed (x : Ctrl F P) (T B i : Nat) :=
  let o := x.index (slot T i)
  recode (x.index (B+i)) (x.index o) (x.index (o+1)) (x.index (o+2))
    (x.index 28) (x.index 25) i (x.index 22) (x.index 23)

theorem zeroPointer (lo : 0<T) (z : Option Nat) : pointer T z=0 ↔ z=none := by
  cases z with
  | none => exact iff_of_true rfl rfl
  | some i =>
    have ne : slot T i≠0 := by unfold slot;omega
    simp [pointer,ne]

theorem visibleCorrect (p : OpenPhase sc u f w)
    {A : ParityUnits.Units f.desk.s.g Nat} (fork : Fork A j k c)
    (here : i∈f.desk.shelf.axes)
    (active : f.desk.s.activeKey c (f.desk.s.g.block i)) (lo : 0<T) :
    visible (code (f.desk.s.g.role i)) (pointer T (f.desk.s.prev (f.desk.s.g.block i)))
      (f.desk.s.gate (f.desk.s.g.block i)) i =
      if f.desk.s.candidate i then 1 else 0 := by
  have rel := armCandidate p fork here active
  have one : code (f.desk.s.g.role i)=1 ↔ f.desk.s.g.role i=.plus := by
    cases f.desk.s.g.role i <;> decide
  simp only [visible,one,zeroPointer lo,rel]
  grind

theorem changedCorrect (p : OpenPhase sc u f w)
    {A : ParityUnits.Units f.desk.s.g Nat} (fork : Fork A j k c)
    (here : i∈f.desk.shelf.axes) (lo : 0<T) :
    changed (code (f.desk.s.g.role i))
      (decide (f.desk.s.activeKey c (f.desk.s.g.block i))).toNat
      (pointer T (f.desk.s.prev (f.desk.s.g.block i))) (f.desk.s.gate (f.desk.s.g.block i))
      (pointer T (f.desk.s.before c)) (f.desk.s.mouth c) i =
      if f.desk.s.activeKey c (f.desk.s.g.block i) then
        if f.desk.s.keep c i then 1 else 0
      else code (f.desk.s.g.role i) := by
  by_cases a : f.desk.s.activeKey c (f.desk.s.g.block i)
  · simp only [changed,decide_eq_true a,Bool.toNat_true,Nat.one_ne_zero,ite_false,
      zeroPointer lo,visibleCorrect p fork here a lo,ite_eq_left a,Book.keep]
    grind
  simp [changed,a]

theorem entered {a : Desk F P}
    (hi : i∈(a.clip c m b).shelf.axes) : i=m ∨ i=b ∨ i∈a.shelf.axes := by
  change i∈(a.shelf.applyClip (a.tag c m b)).axes at hi
  unfold Shelf.applyClip at hi
  cases e : (a.tag c m b).stem <;> rw [e] at hi
  case none => exact .inr (.inr hi)
  case some r =>
    dsimp only at hi
    split at hi <;>
      simp only [Shelf.prepare,Shelf.axes,Shelf.rows,Shelf.cols,List.mem_append,List.mem_cons,
        Desk.tag, Cutout.clip] at hi ⊢ <;> grind

theorem computedCorrect (p : OpenPhase sc u f w)
    {A : ParityUnits.Units f.desk.s.g Nat} (fork : Fork A j k c)
    (arm : PortArm.Marked T (physical n) x f.desk.s c)
    (lo : 0<T) (mouth : x.index 25=f.desk.s.mouth c)
    (tip : x.index 22=m) (bud : x.index 23=b)
    (old : Words n R x f.desk)
    (hi : i∈(f.desk.clip c m b).shelf.axes) (small : i<physical n) :
    computed x T (bank n R) i=code ((f.desk.clip c m b).s.g.role i) := by
  have low := arm.directory.slots.bounded i small
  simp only [computed,recode,tip,bud,Desk.clip,Book.fold]
  by_cases eq : i=m ∨ i=b
  · rcases eq with e|e <;> simp [e,PortClockShift.code]
  obtain ⟨tm,bm⟩ := not_or.mp eq
  have here := (entered hi).resolve_left tm |>.resolve_left bm
  rw [ite_eq_right tm,ite_eq_right bm,ite_eq_right eq,arm.directory.slots.addr i small,
    arm.painted _ low,arm.directory.links.prev _ low,arm.directory.links.gate _ low,
    arm.previous,mouth,old i here]
  refine (changedCorrect p fork here lo).trans ?_
  split <;> first | rfl | split <;> rfl

#print axioms zeroPointer
#print axioms visibleCorrect
#print axioms changedCorrect
#print axioms entered
#print axioms computedCorrect

end PortRole
