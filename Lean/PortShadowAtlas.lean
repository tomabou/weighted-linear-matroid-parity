import PortShadowOrdinary
import PortOrderSetup
/-! Actual launch from the post-loop Atlas panel. Pin the original
special labels in the same local registers used to decode the order.
No rows, external signs or side probes are supplied by a caller. -/
namespace PortShadow
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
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
open PortChart.Exit.Sweeper (Within Plays Cue deck order sweep Complete Present Realized doneOnce)
open PortChart.Exit.Sweeper.Driver (price program)
open PortChart.Replay (Untouched)
open PortClip (Owners Tags)
variable {ds es : List Cue} {postS : Store F}
open PortLaunch.Records (ptr Item)
open PortClockShift (code)
open PortScanTariff (packet)
open ParityPrice (Lex)
open PortRecordStart (Sources Payload Banks)
open PortRecordBank (Trees labels)
open PortRole (Words bank bits)
variable {a : Desk F P} {cap : Option (Lex P)} {trees : Trees}
open PortRefresh (Plan Prices)
open PortDeadlineMerge (key)
variable {δ : Lex P}
open PortAtlas (Cycle Actual Panel)
open PortScanRecovered (roster)
variable {D : Job F P} {orig : Ctrl F P} {c : Cycle F P} {rec : Record}

def pin (t : Table) := PortOrder.enter t ;;ₚ PortOrder.commands PortOrder.geometry ;;ₚ
  PortOrder.commands PortOrder.pairs ;;ₚ PortOrder.align
def atlas (t : Table) := ordinary t ;;ₚ pin t

theorem pinRun (h : Actual t D orig c rec x) (wide : 128≤header t) :
    ∃ y,Runs D.sc D.u (pin t) x y (759*D.N+102) ∧ PortOrder.Quiet x y ∧
       PortOrder.Fixed t D (orig.index 2) y := by
  obtain ⟨v,j,g,f⟩ := PortOrder.enterRun D.sc wide h.prepared.loaded.space h.arena
    h.prepared.resident.banks.manifest h.prepared.resident.buffer.live.factors.dim
  obtain ⟨z,k,a,s⟩ := PortOrder.geometryRun D.sc f
  obtain ⟨d,e,b,p⟩ := PortOrder.pinRun D.sc s
  obtain ⟨y,r,m,o⟩ := PortOrder.alignRun D.sc p
  exact ⟨y,(j.seq (k.seq (e.seq r))).mono (by omega),g.trans (a.trans (b.trans m)),o⟩

theorem fromPanel (h : Panel t D orig c rec x) (wide : 128≤header t) :
    ∃y,Runs D.sc D.u (atlas t) x y (1332*D.N+239) ∧ Bridge t D (orig.index 2) x y ∧
      Actual t D orig c rec y ∧ Plan t D.u (orig.index 2) y (roster D) c.desk ∧
      Signed D.u.n (orig.index 2) y c.desk c.purse ∧
      PortOrder.Fixed t D (orig.index 2) y ∧ c.desk.shelf.D=[] ∧ c.desk.shelf.E=[] := by
  obtain ⟨z,j,b,a,p,s,d,e⟩ := ordinaryRun h wide
  obtain ⟨y,k,m,o⟩ := pinRun a wide
  have keep : Protected t D.u (orig.index 2) z y :=
    ⟨fun i l _ _=>m.keep i (by omega),m.field,fun _ _ _=>congrFun m.val _,m.res⟩
  have low := PortRole.space p.arena wide
  have actual : Actual t D orig c rec y := a.keep keep
    (fun i l _=>m.keep i (by unfold mark at l;omega))
  refine ⟨y,(j.seq k).mono (by omega),⟨?_,?_,?_,m.res.trans b.result⟩,actual,?_,
    s.copy m.val,o,d,e⟩
  · intro i l;exact (m.keep i (by omega)).trans (b.index i l)
  · intro i l r;exact (congrFun m.val i).trans (b.val i l r)
  · intro i l;exact (m.field _ l).trans (b.field _ l)
  exact p.relocated (fun i l=>m.keep i (by omega)) (p.prices.read m.val)

#print axioms pinRun
#print axioms fromPanel

end PortShadow
