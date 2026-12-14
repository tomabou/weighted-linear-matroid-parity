import PortAtlasRoot
import PortStripsMount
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
open PortCue (SweepReturn)
open PortPulse (renameAt)
open PortScanRecovered (roster labels)
open RollKernel (Recipe)
variable {K : Nat}
open PortClip (roots rootsFee Tested)

def Moment (D : Job F P) (c : Cycle F P) :=
  ∃ page : Sample F P, Tail D c page.shot ∧
    ∃ δ,0≤δ ∧ page.timed D.sc=some δ ∧ c.log=page.s.tick δ

structure Node (t : Table) (D : Job F P) (R : Nat) (d : Bid) (S : Labels)
    (s : Store F) (x : Ctrl F P) (r : Roster) (A : L→Nat→F) (rs : List L) (E : List Nat)
    (c : Cycle F P) (i j : Nat) : Prop where
  ready : Pending t D R d S s x r A rs E c
  hit : c.desk.meet=some (i,j)
  win : pair x=(i,j)
  moment : Moment D c

theorem Node.copy (h : Node t D R d S s x r A rs E c i j) (wide : 128≤header t)
    (quiet : Fence D.u.n R x y) (fixed : Preserved D.u.n R x y) :
    Node t D R d S s y r A rs E c i j := by
  let old := h.ready.state
  let plan := old.shape.panel
  have frame := quiet.panel wide old.circuit plan.words plan.prices
  exact ⟨⟨⟨quiet.circuit wide old.circuit,⟨frame,old.shape.board.copy fixed,old.shape.dir⟩,
    PortShadow.SignedAt.copy old.signed quiet.val⟩,h.ready.clear,h.ready.owns,h.ready.invoice⟩,
    h.hit,(quiet.pair (plan.geo wide).2.2.2).trans h.win,h.moment⟩

theorem Node.relocate (h : Node t D R d S s x r A rs E c i j)
    (wide : 128≤header t) (pc : Nat) :
    Node t D R d S s (jump x pc) r A rs E c i j :=
  h.copy wide ⟨fun _ _ _=>rfl,rfl,fun _ _=>rfl,rfl⟩ (fun _ _ _=>rfl)

theorem Node.stage (h : Node t D R d S s x r A rs E c i j) (wide : 128≤header t) :
    ∃ y,Runs D.sc D.u (stash t) x y (220*D.N+67) ∧
      Node t D R d S s y r A rs E c i j ∧
      (∀ k ys,c.pool=k::ys→y.index (scratch D.u.n R)=2*k) := by
  obtain ⟨y,k,r,m,e⟩ := stashRun D.sc h.ready.state.shape.panel wide
    h.ready.state.circuit.prepared.loaded.stored
  exact ⟨y,k,h.copy wide r m,e⟩

theorem Node.meeting (h : Node t D R d S s x r A rs E c i j)
    (same : c.desk.ancestorAt i=c.desk.ancestorAt j) :
    Encounter t D.u R d S c.ledger s x r c.log c.pool c.archive D.sc A rs E c.line c.purse i j :=
  h.ready.state.circuit.encounter h.ready.clear h.win h.hit same

theorem Finale.test (h : Finale t D R d S s x r A rs E c prev i j)
    (wide : 128≤header t) :
    ∃ y,Runs D.sc D.u (roots t) x y (rootsFee D.u.n) ∧
      Node t D R d S s y r A rs E c i j ∧
      (PortChart.test y (.le 18 11) ↔ c.desk.ancestorAt i≠c.desk.ancestorAt j) := by
  let tag := h.here.atHit
  obtain ⟨y,r,b⟩ := tag.circuit.testRoots tag.raw h.pair
  let fr := b.frame
  have geo := tag.shape.panel.geo wide
  have board := tag.shape.board.copy (y:=y) (fun i l u=>fr.same i
    (by unfold base at l;omega) (by unfold PortArm.limit mark;unfold output at u;omega))
  have roles : Words D.u.n R y c.desk := by
    intro l a
    rw [fr.same _ (by unfold bank;omega) (by unfold bank mark;omega)]
    exact tag.shape.panel.words l a
  have prices : Prices t D.u y c.desk := by
    intro l a
    rw [key,fr.val]
    exact tag.shape.panel.prices l a
  refine ⟨y,r,⟨⟨⟨b.circuit,⟨initial b.circuit roles prices,board,tag.shape.dir⟩,
    PortShadow.SignedAt.copy tag.signed fr.val⟩,h.here.clear,h.here.owns,h.here.invoice⟩,
    h.pair,b.pair,h.moment⟩,?_⟩
  rw [PortChart.test,b.flag,b.cursor.zero]
  change (if c.desk.ancestorAt i=c.desk.ancestorAt j then 1 else 0 : Nat)≤0 ↔ _
  by_cases eq : c.desk.ancestorAt i=c.desk.ancestorAt j <;> simp [eq]

#print axioms Node.stage
#print axioms Finale.test
end PortStrips
