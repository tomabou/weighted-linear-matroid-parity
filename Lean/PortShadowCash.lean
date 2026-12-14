import PortShadowColumns
import PortTwinHarvest
import PortRefreshShift
/-! Turn all signed prices into the column representation just before
a pivot. Only the durable shadow is modified, not the active keys. -/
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
open PortScrub (Start atStep atRun)
open PortRoster (Slot)
open PortGauge.Cache (raw)
open PortChart.Exit (Harvest)

def openShadow (t : Table) := PortScrub.seed t ;;ₚ atStep 23 16 1
def cash (t : Table) := openShadow t ;;ₚ columns

structure Only (x y : Ctrl F P) (D N : Nat) : Prop where
  ix : ∀i,i<10∨36<i→y.index i=x.index i
  val : ∀i,i<D∨D+2*N≤i→y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result

theorem openShadowRun (sc : Scalars P) (p : Plan t u R x r a) :
    ∃y,Runs sc u (openShadow t) x y (465*physical u.n+80) ∧ Untouched x y 10 36 ∧
      Start (physical u.n) (mark u.n R) (extent t u) y ∧ y.index 23=base u.n R := by
  obtain ⟨v,j,f,h⟩ := PortScrub.seedRun sc p.space p.arena p.size
  obtain ⟨y,k,m⟩ := atRun sc u v 23 16 1 (by decide) (by decide)
  refine ⟨y,(j.seq k).mono (by rw [h.size];omega),⟨fun i e=>
     (m.fix i (by omega) (by omega)).trans (f.same i e),m.field.trans f.field,m.val.trans f.val,
     m.res.trans f.res⟩,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · exact (m.fix _ (by decide) (by decide)).trans h.size
  · exact (m.fix _ (by decide) (by decide)).trans h.archive
  · exact (m.fix _ (by decide) (by decide)).trans h.owners
  · exact (m.fix _ (by decide) (by decide)).trans h.labels
  · exact (m.fix _ (by decide) (by decide)).trans h.roles
  · exact (m.fix _ (by decide) (by decide)).trans h.root
  · exact (m.fix _ (by decide) (by decide)).trans h.work
  rw [m.sum,h.size,h.work]
  unfold PortScrub.workBase mark base;omega

theorem side (s : Slot) (v : Lex P) :
    onRow s.code v=if Slot.rows false s then -v else v := by
  cases s <;> rfl

theorem cashRun (sc : Scalars P) (p : Plan t u R x r a) (wide : 128≤header t)
    (old : Signed u.n R x a w) :
    ∃y,Runs sc u (cash t) x y (486*physical u.n+88) ∧ Only x y (base u.n R) (physical u.n) ∧
      ∀i∈a.shelf.axes,raw y (base u.n R) i=ParityPivotDual.col a.shelf.rows w.p i := by
  obtain ⟨z,j,m,s,b⟩ := openShadowRun sc p
  have hi := PortRole.space p.arena wide
  obtain ⟨y,k,e⟩ := columnsRun sc u s.size s.archive b (by omega)
  refine ⟨y,(j.seq k).mono (by omega),⟨fun i h=>(e.same i (by omega)).trans (m.same i h),
      fun i h=>(e.val i h).trans (congrFun m.val i),e.field.trans m.field,e.res.trans m.res⟩,?_⟩
  intro i im
  have hb := p.bound _ im
  change key y (ptr (base u.n R) i)=_
  rw [e.read i hb,m.same _ (by omega),p.encoded i hb,side,(old.copy m.val) i im]
  simp only [ParityPivotDual.col,p.sides.rows i hb]

theorem cashHarvest (sc : Scalars P) (h : Harvest F P) (p : Plan t u R x r h.front.desk)
    (wide : 128≤header t) (old : Signed u.n R x h.front.desk h.ledger) :
    ∃y,Runs sc u (cash t) x y (486*physical u.n+88) ∧ Only x y (base u.n R) (physical u.n) ∧
      ∀i∈h.board.beforeRows++h.board.beforeCols,
        raw y (base u.n R) i=ParityPivotDual.col h.board.beforeRows h.board.a i := by
  obtain ⟨y,j,m,col⟩ := cashRun sc p wide old
  have e := PortTwin.axes h
  refine ⟨y,j,m,?_⟩
  intro i im
  have mem := (e.1.append e.2).mem_iff.mpr im
  rw [col i mem]
  simp only [ParityPivotDual.col,e.1.mem_iff];rfl

#print axioms openShadowRun
#print axioms side
#print axioms cashRun
#print axioms cashHarvest

end PortShadow
