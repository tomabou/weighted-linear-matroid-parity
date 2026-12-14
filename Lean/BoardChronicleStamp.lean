import BoardChroniclePhysicalSwitch
import BoardChronicleTape
import PortChartReleaseClaims
namespace PortEpoch.Physical.Door
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Replay (Untouched)
open PortScanArena (Arena)
open PortFreshBank (Space)
open TensorBlocks (Table)
open StencilPort (header)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F P:Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {u:Input F P} {x y z:Ctrl F P} {t:Table} {N R p:Nat} {ks:List Nat}
    {s:FiveStore.Store F}

open PortScrub (atRun atStep)
open PortScanArena (limit mark Protected)
open PortClip (Live)
open PortFreshBank (top)
variable {j d r c K:Nat} {s₁:FiveStore.Store F}
open RollKernel (Recipe)
open FiveStore (eval)
open Schur (Issued Trail)
open StencilPivotCursor (Stable key)
open StencilStartup (directory)
open PortChart (tape)
open PortChart.Exit (Books)
open PortGauge.Trim.Yard.Files (zeroCell)
open Reader.Bit (release readRelease qblock)
open Reader (Quiet)
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] {M S T U k q:Nat} {w:Books P}
open PortChart.Exit (Station Cabinet)
open PortChart.Exit.Sweeper (Realized)
open ForestLine.Executable (Frontline)
open PortRoster (Encoded Roster)
variable {X : Frontline F P} {rr:Roster} {sc:Scalars P}
open PortOwnerView.Arm (Stated data)
open BoardWalk (Legs)
open ParityPrice (Lex)
open Schur (Cleared retireRoster parent gate)
open PortRoster (Shows)
open RebuildRetire (retired)
open ForestLine (Touch)
open PortChart.Exit (owns Network Turnstile)
open PortChart.Exit.Sweeper (Present Complete)
open PortCue (ActiveClaims)
open FiveStoreLayout (record empty)
open PortPivotBook (held)
open PortClipVacant (Zero)
open ForestLine.Executable (Shelf)
variable {V:PortPrefix.Book F P} {L:List Nat} {Y:Frontline F P} {δ:Lex P}

def bit (rr:Roster) (X:Frontline F P) (w:Books P) (k:Nat) : Ticket :=
  let cell:=Schur.target rr (parent X w k) (gate X w k)
  .field cell.1 cell.2

def stamped (n:Nat) (V:PortPrefix.Book F P) (s:FiveStore.Store F) (j:Nat)
    (rr:Roster) (X:Frontline F P) (w:Books P) (k:Nat) :=
  readBook n (Schur.journal V s (w.link k).1 (w.link k).2 (w.stalk k) j) [bit rr X w k]

structure Stamp (u:Input F P) (X:Frontline F P) (V:PortPrefix.Book F P)
    (s:FiveStore.Store F) (L:List Nat) : Prop where
  stored : held u.n V s
  real : Realized X s
  present : Present X.desk s
  claims : ActiveClaims X.desk X.mark (V.log.edits.foldl record empty)
  zero : PortClipVacant.Zero (eval s) L

theorem Stamp.extended (p:Stamp u X V s L) (xs:List Ticket) :
    Stamp u X (readBook u.n V xs) s L :=
  ⟨p.stored,p.real,p.present,p.claims,p.zero⟩

theorem bitValid (st:Station sc u X w) (mk:k∈w.cs) (pay:w.falling X.desk X.mark k=true)
    (cab:Cabinet X w) (bd:∀i∈X.desk.shelf.axes,i<physical u.n) (rr:Roster) :
    (bit rr X w k).valid (physical u.n) := by
  obtain ⟨touch,_,_⟩:=Schur.survived st mk pay cab
  obtain ⟨lp,lg⟩:=Shelf.places st.armed.ready.live.sparse touch
  have l:=bd _ lp
  have r:=bd _ lg
  simp only [bit,Ticket.valid,Schur.target,Schur.left,Schur.right]
  split<;>exact ⟨by assumption,by assumption⟩

theorem Stamp.enter (p:Stamp u X V s L) (st:Station sc u X w) (mk:k∈w.cs)
    (pay:w.falling X.desk X.mark k=true)
    (yB:Y.desk.shelf.B=X.desk.shelf.B) (yN:Y.desk.shelf.N=X.desk.shelf.N)
    (yD:Y.desk.shelf.D=RebuildRep.D (retired (st.shiftBoard δ) k mk).w)
    (yE:Y.desk.shelf.E=RebuildRep.E (retired (st.shiftBoard δ) k mk).w)
    (yM:Y.desk.shelf.M=(retired (st.shiftBoard δ) k mk).M)
    (keep:∀i b,owns X.desk X.mark i b→b≠w.stalk k→owns Y.desk Y.mark i b)
    (net:Network u Y.desk Y.mark (Station.forgetKey (w.tick X.desk X.mark δ) k))
    (tr:Trail u.n s (w.link k).1 (w.link k).2 (w.stalk k) s₁ j) (rr:Roster) :
    Stamp u Y (stamped u.n V s j rr X w k) s₁ L := by
  refine ⟨tr.logged p.stored,tr.relay st mk p.real yB yN yD yE yM keep,?_,?_,tr.zero p.zero⟩
  · exact tr.present (Y:=Y) (δ:=δ) st mk pay yB yN yD yE ⟨p.real,p.present⟩
  exact Schur.journalClaims (Y:=Y) (δ:=δ) (V:=V) (s:=s) (j:=j) st mk pay yB yN yD yE keep net p.claims

#print axioms bitValid
#print axioms Stamp.enter
end PortEpoch.Physical.Door
