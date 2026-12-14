import PortRoleFold

/-! The entry point consumes the collision's own pairing, painted marks
and fork geometry. Arms, owners, donor tags and allocation are untouched
for the subsequent physical edit. -/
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
open PortClip (Encounter Offered opening openFee)
variable {ys : List Nat}

theorem CutSafe.offer (m : CutSafe u.n R x y) (wide : 128≤header t)
    (h : Offered t u R d S v s x r q k ys archive sc A rs E f w i j) :
    Offered t u R d S v s y r q k ys archive sc A rs E f w i j := by
  have p := m.protect wide
  have l := (space h.arena wide).2.2
  have same := m.static l
  have g := h.collision
  refine ⟨⟨p.prepared h.arena g.start,p.session h.arena g.session,g.meet,g.root,g.dir,
      g.valid,g.actual,g.same,(m.fork _ (by decide) (by decide)).trans g.pointer,g.zero⟩,
    ⟨h.arms.directory.copy ?_,?_,h.arms.root,(m.fork _ (by decide) (by decide)).trans h.arms.leader,
      (m.fork _ (by decide) (by decide)).trans h.arms.previous⟩,h.net,p.arena h.arena,?_,
    h.own,h.renew,h.room,(m.fork _ (by decide) (by decide)).trans h.gate⟩
  · intro i lo up
    exact same i (by unfold mark at lo;omega) (by unfold PortArm.limit mark at up;omega)
  · intro i hi
    exact (same _ (by unfold owner mark;omega) (by unfold owner mark;omega)).trans
      (h.arms.painted i hi)
  intro i hi
  exact (same _ (by unfold PortArm.Donor.bank mark;omega)
    (by unfold PortArm.Donor.bank mark;omega)).trans (h.tags i hi)

theorem stage (h : Offered t u R d S v s x r q k ys archive sc A rs E f w i j)
    (p : OpenPhase sc u f w) (wide : 128≤header t)
    (old : Words u.n R x f.desk) :
    ∃ y, Runs sc u (recut t) x y (487*physical u.n+75) ∧ CutSafe u.n R x y ∧
      Offered t u R d S v s y r q k ys archive sc A rs E f w i j ∧
      Words u.n R y (f.fuseAt i j (2*k) (2*k+1)).desk := by
  have st := h.collision.start
  have fork := p.base.armed.ready.live.forkRead h.collision.meet h.collision.root
  have hi := st.loaded.stock.high
  have kh := st.loaded.stock.room k List.mem_cons_self
  have mouth : x.index 25=q.desk.s.mouth (f.desk.indexedFork i j) := h.gate
  have arm : PortArm.Marked (mark u.n R) (physical u.n) x q.desk.s (f.desk.indexedFork i j) :=
    h.arms
  rw [h.collision.session.desk] at arm hi mouth
  obtain ⟨y,run,m,words⟩ := recutRun p fork wide st.loaded.space st.loaded.stored h.arena
    st.resident.buffer.live.factors.dim arm mouth hi kh old
  refine ⟨y,run,m,m.offer wide h,?_⟩
  simp only [Frontline.fuseAt,h.collision.dir]
  exact words

def openRoles (t : Table) := opening t ;;ₚ recut t

theorem openRun (h : Encounter t u R d S v s x r q xs archive sc A rs E f w i j)
    (wide : 128≤header t) (old : Words u.n R x f.desk) :
    ∃ k ys y, xs=k::ys ∧ Runs sc u (openRoles t) x y (1084*physical u.n+212) ∧
      Duplex u.n R x y ∧ Offered t u R d S v s y r q k ys archive sc A rs E f w i j ∧
      Words u.n R y (f.fuseAt i j (2*k) (2*k+1)).desk := by
  obtain ⟨k,ys,z,eq,run,frame,offer⟩ := h.openRun
  have hi := h.prepared.loaded.stock.high
  rw [h.session.desk] at hi
  obtain ⟨y,m,e,p,words⟩ := stage offer h.phase wide
    (old.copy (outsideRoles wide h.arena frame) hi)
  refine ⟨k,ys,y,eq,(run.seq m).mono (by unfold openFee;omega),?_,p,words⟩
  exact ⟨fun i l f m=>(e.keep i l m).trans (frame.same i (by omega) f),
    e.field.trans frame.field,e.val.trans frame.val,e.res.trans frame.res⟩

#print axioms CutSafe.offer
#print axioms stage
#print axioms openRun

end PortRole
