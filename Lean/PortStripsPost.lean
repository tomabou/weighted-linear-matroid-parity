import PortStripsNode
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
open PortCue (sweptBook)
open PortPulseRetire (retired)
open PortClip (released)
variable {o : FiveStore.Op F} {out : Store F} {γ ι : Nat}

abbrev rolled (c : Cycle F P) (i j k : Nat) := sweep (c.line.fuseAt i j (2*k) (2*k+1))
abbrev branchAt (u : Input F P) (c : Cycle F P) (i j : Nat) :=
  renameAt (lines u.m u.n) c.archive c.desk (c.desk.indexedFork i j)
abbrev marked (c : Cycle F P) (i j k : Nat) (r : Roster) :=
  painted c.log c.line i j k r
abbrev tagged (c : Cycle F P) (i j k : Nat) :=
  c.purse.fuse c.line i j (2*k) (2*k+1)
abbrev bookAt (u : Input F P) (c : Cycle F P) (i j k : Nat) (o : FiveStore.Op F) (ι γ : Nat) :=
  sweptBook u (c.line.fuseAt i j (2*k) (2*k+1))
    (retired (PortClip.append c.ledger o ι) (released u c.line i j) γ)

def roll (u : Input F P) (c : Cycle F P) (i j k : Nat) (ys : List Nat)
    (q' : Log F P) (new : PortPrefix.Book F P) : Cycle F P :=
  ⟨rolled c i j k,q',branchAt u c i j,tagged c i j k,new,ys⟩

theorem Node.follow (h : Node t D R d S s x r A rs E c i j)
    (wide : 128≤header t) (same : c.desk.ancestorAt i=c.desk.ancestorAt j)
    (held : x.index (scratch D.u.n R)=2*k)
    (charge : Prices t D.u y (rolled c i j k).desk)
    (sign : Signed D.u.n R y (rolled c i j k).desk (tagged c i j k))
    (fixed : Static D.u.n R x y)
    (paid : SweepReturn t D.u R d S v out y (marked c i j k r) c.log ys
      (branchAt D.u c i j) D.sc A rs E (rolled c i j k) (tagged c i j k))
    (old : c.ledger.log.outer=v.log.outer) :
    ∃ z b, Runs D.sc D.u (mount t) y z (554*D.N+121) ∧
      Charged t D R d S out z (marked c i j k r) A rs E b v ∧
      b.line=rolled c i j k ∧ b.pool=ys ∧ b.archive=branchAt D.u c i j ∧
      b.purse=tagged c i j k ∧ BoardCalendar.History D.sc c.log b.log := by
  obtain ⟨q',circuit,hist⟩ := paid.trace
  have b₀ := h.ready.state.shape.board
  have arr := b₀.copy fixed.preserved
  have pos : 0<physical D.u.n := by have := D.positive;unfold physical;omega
  have saved : y.index (scratch D.u.n R)=2*k :=
    (fixed _ (by unfold scratch;omega) (by unfold scratch;omega)).trans held
  have geo := initial circuit paid.roles charge
  obtain ⟨z,g,tape,deck⟩ := mountRun D.sc wide arr geo (normal (h.meeting same) k) saved
  let b := roll D.u c i j k ys q' v
  have after : Done t D R d S out z (marked c i j k r) A rs E b :=
    ⟨⟨tape.circuit wide circuit,⟨tape.panel wide circuit paid.roles charge,deck,circuit.session.armed.ready.side⟩,
      PortShadow.SignedAt.copy sign tape.val⟩,paid.clear,paid.names,paid.ledger⟩
  obtain ⟨page,tail,δ,nn,date,snap⟩ := h.moment
  have h₁ : BoardCalendar.History D.sc (page.s.tick δ) b.log := by rw [←snap];exact hist
  have live := after.issue tail old (exactStep nn date h₁)
  exact ⟨z,_,g,live,rfl,rfl,rfl,rfl,hist⟩

#print axioms Node.follow
end PortStrips
