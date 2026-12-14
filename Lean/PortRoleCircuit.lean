import PortRoleLone
import PortArmStartup

/-! The caller can execute the owner edit and the corresponding
two role writes as one operation, obtaining both the semantic
state and the new resident words. No role, endpoint length or
auxiliary address is an input register. -/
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

theorem Safe.circuit (m : Safe u.n R x y) (wide : 128≤header t)
    (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀) :
    Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ := by
  apply h.keep (m.protect wide)
  have lo := (space h.arena wide).2.2
  intro j l b
  exact m.static lo j (by unfold mark at l;omega) (by unfold mark at b;omega)

theorem outsideRoles (wide : 128≤header t) (h : Arena t u R x)
    (a : PortClip.Safe u R x y) : Same u.n R x y := by
  have lo := (space h wide).2.2
  intro i ge _
  unfold bank at ge
  exact a.same i (by omega) (by unfold mark;omega)

structure Duplex (n R : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀ i,i<10 ∨ 37<i → i<mark n R ∨ mark n R+8*physical n≤i →
    i<bank n R ∨ bank n R+physical n≤i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

def rise (t : Table) := activate t ;;ₚ awakening t

theorem riseRun
    (h : Circuit t u R d S v s x r q xs archive sc A rs E f w (pending u archive))
    (wide : 128≤header t) (cl : Clear f) (win : PortClockShift.pair x=(i,j))
    (no : f.desk.meet=none) (disc : f.desk.discover=some (i,j))
    (unmarked : f.mark (f.desk.s.g.block j)=none) (old : Words u.n R x f.desk) :
    let b := wakeAt archive f.desk j
    let a := f.rising i j
    let q' := q.wake (f.pool j) i j
    ∃ y,Runs sc u (rise t) x y (886*physical u.n+159) ∧ Duplex u.n R x y ∧
      Circuit t u R d S v s y r q' xs b sc A rs E a w (noted u b) ∧
      Words u.n R y a.desk ∧ History sc q q' ∧ a.desk.stock < f.desk.stock ∧ Clear a := by
  intro b a q'
  have high := h.prepared.loaded.stock.high
  rw [h.session.desk] at high
  obtain ⟨m,g,d,words⟩ := awake h.session.armed.ready unmarked disc wide
    h.prepared.loaded.space h.arena h.prepared.resident.buffer.live.factors.dim
    (congrArg Prod.snd win) high old
  have h' := d.circuit wide h
  have win' := (d.step (space h.arena wide).2.2).trans win
  obtain ⟨y,p,l,h'',hist,k,c⟩ := h'.wake cl win' no disc
  exact ⟨y,(g.seq p).mono (by unfold PortClip.wakeFee;omega),
    ⟨fun j a b h =>(l.same j (by omega) b).trans (d.keep j a h),
      l.field.trans d.field,l.val.trans d.val,l.res.trans d.res⟩,
    h'',words.copy (outsideRoles wide h'.arena l) high,hist,k,c⟩

#print axioms Safe.circuit
#print axioms outsideRoles
#print axioms riseRun

end PortRole
