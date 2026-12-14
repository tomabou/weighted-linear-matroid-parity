import BoardChroniclePatched
import BoardAvailable
import PortChartSweepCapZero
import PortChartRoundEvent
namespace PortUnary
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Exit (Station Books)
open PortChart.Exit.Chronicle (cue command thin singleBook Active Priced Action Cash Journal)
open PortChart.Exit.Sweeper (Cue Realized Within)
open PortChart.Exit.Sweeper.Driver (fork tag selected shut shutHold)
open PortBill (physical lines)
open FiveBound (width)
open PortScanArena (lift liftRun)
open PortPivotBook (held)
open PortPrefix (size Extends)
open PortEpoch (Account)
open PortClip (Live Returned)
open TensorBlocks (Table)
open FiveStore (Store)
open ForestLine.Executable (Frontline)
open BoardCalendar (Sample)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc:Scalars P} {t:Table} {x y:Ctrl F P} {a b i j:Nat}
  {s:Frontline F P} {w:Books P} {e:Cue} {old post:Store F}
  {V:PortPrefix.Book F P} {rank rem:Nat} {d d':PortLedger.Record} {label:Nat→Nat}
  {pts:List (Sample F P)}
local notation "op" => cue s.desk (command s i j)

local notation "future" => singleBook V s i j
open ParityPrice ParityGuard ParityUnits ParitySenderTrack
open ForestLine.Executable (Desk Cutout)
variable {m:Desk F P} {c:Cutout} {R N T n r l k:Nat}

open PortChart.Replay (Untouched jumped hop hopRun)
open PortArm (Directory slot owner pointer)
open PortArm.Donor (Tagged bank)
open PortRoster.Stem (encode)
open ForestLine.Executable.Desk (Response)
open PortChart.Exit.Chronicle (send)
variable {o:Response} {mark:Nat→Option Nat} {z:Ctrl F P} {B C:Nat}
set_option linter.unusedSimpArgs false
open ForestLine.Executable (Book)
open PortArm (limit)
set_option linter.unusedSimpArgs false
variable {book:Book P}

open PortScanArena (Arena Protected)
open StencilPort (header)
open PortFreshBank (Space)
local notation "T₀" => PortScanArena.mark u.n R
local notation "N₀" => physical u.n
local notation "futureLine" => s.fuseAt i j a b

open BoardCalendar (Log Adjust History)
open PortChart.Exit.Chronicle (Tail cueTick singleCharge)
open PortOuterDebit (put)
open PortChart.Exit.RoundState.Rotor (Sheet Ready Debit Bill)
variable {log₀:Log F P} {clock:Sample F P}


theorem tickZero (l:Log F P) : l.tick 0=l := by
  have fit:(fun i => move (l.desk.s.g.role i) (l.desk.s.g.h i) (0:Lex P))=l.desk.s.g.h:=by
    funext i
    cases l.desk.s.g.role i <;> simp only [move] <;> grind
  have off:l.desk.s.origin-0=l.desk.s.origin:=by grind
  unfold Log.tick Desk.bump Book.bump ParityGuard.advance
  rw [fit,off]

def record (l:Log F P) (o:Response) :=
  match o with
  | .fuse=>l
  | .swing d r=>l.swing d r
  | .scrub d r=>l.scrub d r

local notation "follow" => record clock.s (command s i j)

theorem track (h:Station sc u s w) (hit:s.desk.meet=some (i,j))
    (same:s.desk.ancestorAt i=s.desk.ancestorAt j)
    (re:clock.s.Reversible s.mark) (eq:clock.s.desk=s.desk)
    (un:command s i j≠.fuse) (a b:Nat) :
    Adjust sc (clock.s.tick 0) (follow) ∧
    (follow).desk=(s.fuseAt i j a b).desk ∧
    (follow).Reversible (s.fuseAt i j a b).mark := by
  rw [tickZero]
  let c:=s.desk.indexedFork i j
  change Adjust sc clock.s (follow) ∧
    (follow).desk=(command s i j).apply s.desk c a b ∧
    (follow).Reversible ((command s i j).next s.desk c b s.mark)
  cases dir:command s i j with
  | fuse=>exact False.elim (un dir)
  | scrub child root=>
    exact ⟨.edits Log.scrubbed,congrArg (fun desk:Desk F P=>desk.scrub child root) eq,
      re.cleared _ _⟩
  | swing child root=>
    have live:=h.armed.ready.live
    have routed:=live.routed h.armed.ready.active hit (live.forkRead hit same)
    change s.desk.Admissible sc c (command s i j) at routed
    rw [dir] at routed
    have rev:=re.available h.armed eq hit same dir
    have mark: s.mark (clock.s.desk.s.g.block child)=some child:=by rw [eq];exact Log.routedMark dir
    have turn:clock.s.desk.s.Turning sc child root:=by
      rw [eq]
      cases routed with | swing p _ _=>exact p
    exact ⟨.edits (Log.swung turn rev),congrArg (fun desk:Desk F P=>desk.swing child root) eq,
      re.swung mark root⟩

theorem zeroRead (clock:Sample F P) (sc:Scalars P) (cap:clock.cap=some 0) :
    clock.timed sc=some 0 := by
  rw [Sample.timed,Desk.order_eq clock.sparse clock.rows clock.cols,cap]
  exact PortChart.Exit.Sweeper.zeroClock clock.sparse sc


#print axioms tickZero
#print axioms track
#print axioms zeroRead
end PortUnary
