import PortRefreshPack
/-! Derive sorted class inputs and inverse records for a genuinely
refreshed panel. There is no size restriction beyond physical names. -/
namespace PortRefresh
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

def gather (t : Table) := prepare t ;;ₚ PortClass.cmd

structure Gathered (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P)
    (a : Desk F P) (cap : Option (Lex P)) : Prop where
  src : Sources y (8*u.n) (task u.n a cap)
  first : y.index 27=queue (physical u.n) R
  last : y.index 30≤queue (physical u.n) R+4*physical u.n
  size : y.index 35=physical u.n
  payload : Payload y (queueBase t u) R (task u.n a cap)
  addr : y.index 23=queueBase t u
  alloc : y.index 97=heap (physical u.n) R
  keep : ∀ i,(i<10 ∧ i≠1) ∨ 38<i ∧ i≠97 → i<queueBase t u ∨ positions t u≤i →
    i<queue (physical u.n) R ∨ heap (physical u.n) R≤i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Plan.gather (h : Plan t u R x r a) (wide : 128≤header t) (cap : Option (Lex P)) (sc : Scalars P) :
    ∃ y,Runs sc u (PortRefresh.gather t) x y (604*physical u.n+123) ∧ Gathered t u R x y a cap := by
  have geo := h.geo wide
  have pos := h.space.legal
  obtain ⟨b,g,l⟩ := h.stage wide cap sc
  obtain ⟨y,m,z⟩ := PortClass.run sc u l.ready
  have low := l.ready.layout.lo
  have ptr := l.addr
  have high := l.alloc
  unfold heap at high
  have src := z.sources (show 0<8*u.n by omega) (by unfold physical;omega) low
    (by unfold queue;omega) l.dim (by omega) (by unfold physical at *;omega)
  rw [h.pin cap,h.pin cap,h.pin cap,h.pin cap] at src
  have eq (i) (lo : i<10 ∨ i=23 ∨ i=35 ∨ 38<i)
      (outside : i<queue (physical u.n) R ∨ heap (physical u.n) R≤i) :
      y.index i=b.index i := by
    unfold queue heap at outside;exact z.keep i (by omega) (by unfold queue;omega)
  refine ⟨y,(g.seq m).mono (by omega),
    ⟨src.1,src.2.1,src.2.2.1,src.2.2.2,z.order.1,
      PortRecordStart.sendersEq (R:=rows u.n a) (C:=cols u.n a) rfl (fun _=>rfl)
        (h.same.nodup_iff.mpr h.clear)⟩,z.start,?_,
    (eq 35 (by decide) (by omega)).trans l.ready.width,
    ⟨l.payload.small,?_⟩,(eq 23 (by decide) (by omega)).trans ptr,
    (eq 97 (by decide) (by omega)).trans l.alloc,
    fun i m a b=>(eq i (by omega) b).trans (l.keep _ m a b),z.field.trans l.field,
    z.val.trans l.val,z.res.trans l.res⟩
  · have top := z.bound
    have a := z.order
    have b := z.ic.stop
    have c := z.ir.stop
    omega
  intro i mi
  obtain ⟨lo,lim⟩ := l.payload.small i mi
  unfold Item
  rw [eq _ (by omega) (by unfold queue;omega),eq _ (by omega) (by unfold queue;omega),z.val]
  exact l.payload.read i mi

#print axioms Plan.gather

end PortRefresh
