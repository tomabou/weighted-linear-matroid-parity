import PortStripsFence
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word sweep
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


open PortRefresh (Filled)
open PortDeadlineMerge (key)
open PortRole (bank)
open PortZero (post)
variable {i j : Nat}

open PortOrder (contact Branch)
open PortClockShift (pair Stable)
open PortChart.Replay (jumped hop hopRun)
open PortClip (capture)

open BoardCalendar (Sample)
open PortLedger (UniqueIn)
open ParityPrice (Lex)
open PortRefresh (task period)
variable {δ : Lex P}

open PortAtlas (Cycle Page Tail amount weight extendMore appendStep)
open PortCue (Invoiced SettledLedger ActiveClaims)
open PortBill (lines)
open PortPulse (wakeAt)
open PortClockShift (pair)
open PortPrefix (spent diff Certified Extends size)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortOuterDebit (put)
open FiveScanOuter (Chain Step Snapshot)
variable {c b : Cycle F P} {prev cur later : PortPrefix.Book F P}

open PortOrder (Quiet Word commands commandsRun endAt)
open PortFreshBank (Space Stored)
open PortRefresh (initial)
open PortShadow (Signed Static)
open PortClip (Encounter)
open PortChart.Replay (Untouched)
variable {k : Nat} {ys : List Nat}
open PeelArray (Block)
variable {n p l b₀ e : Nat}
open ForestLine.Executable (Shelf Clip)
open PortChart.Exit.Sweeper (scan probe sweep order)
open PortRoster (edit)
open PortRoster.Stem (active)
open PortRoster.Roles (Notice leftClass rightClass)
open PortClip (painted site)
variable {next old : Desk F P}

def afterAxes (a : Desk F P) := (a.shelf.B,a.shelf.D,a.shelf.N,a.shelf.E)

theorem sameSlots (f : Frontline F P) (xs : List Nat) :
    afterAxes (scan f xs).desk=afterAxes f.desk := by
  induction xs generalizing f with
  | nil => rfl
  | cons i xs ih =>
    rw [scan,ih,probe]
    split <;> rfl

def FoldAt (a b : Desk F P) (r : Roster) (i : Nat) : Prop :=
  b.shelf.B=a.shelf.B ∧ b.shelf.N=a.shelf.N ∧
  ((r i).code=1 ∧ b.shelf.D=i::a.shelf.D ∧ b.shelf.E=(i+1)::a.shelf.E ∨
   (r i).code=2 ∧ b.shelf.D=(i+1)::a.shelf.D ∧ b.shelf.E=i::a.shelf.E)

theorem folded (a b : Desk F P) (i : Nat) (d : Clip) (r : Roster)
    (tip : d.tip=i) (bud : d.bud=i+1) (normal : d.stem=some p)
    (data : afterAxes b=((a.shelf.applyClip d).B,(a.shelf.applyClip d).D,
      (a.shelf.applyClip d).N,(a.shelf.applyClip d).E)) :
    FoldAt a b (PortRoster.Stem.mark r a.shelf d) i := by
  simp only [afterAxes,Prod.mk.injEq] at data
  simp only [FoldAt,data.1,data.2.1,data.2.2.1,data.2.2.2,Shelf.applyClip,normal,
    PortRoster.Stem.mark,tip,bud]
  by_cases h : p∈a.shelf.rows
  · simp [h,Shelf.prepare,active,Notice.apply,edit,leftClass,PortRoster.Slot.code]
  simp [h,Shelf.prepare,active,Notice.apply,edit,rightClass,PortRoster.Slot.code]

theorem normal (h : Encounter t u R d S v s x r q xs archive sc A rs E f w i j) (k : Nat) :
    FoldAt f.desk (sweep (f.fuseAt i j (2*k) (2*k+1))).desk (painted q f i j k r) (2*k) := by
  obtain ⟨p,stem⟩ := h.inherited k
  obtain ⟨eq,_⟩ := h.clear.structural h.phase h.hit h.same
  unfold painted site PortRosterFuse.clip
  unfold site PortRosterFuse.clip at stem
  rw [h.session.desk] at stem ⊢
  apply folded _ _ _ _ _ rfl rfl stem
  rw [sweep,sameSlots,Frontline.fuseAt]
  dsimp only
  rw [eq]
  rfl

#print axioms sameSlots
#print axioms normal
end PortStrips
