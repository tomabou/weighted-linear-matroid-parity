import PortRoleSweep
import PortRolePointers

/-! Unconditional physical role update on every active arm of a
forward fold, including interior subblocks and source-only folds. -/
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
open PortFreshBank (Stored Space)

def recut (t : Table) := locateBoth t ;;ₚ sweep

structure CutSafe (n R : Nat) (x y : Ctrl F P) : Prop extends Safe n R x y where
  fork : ∀ i,24≤i→i≤28→y.index i=x.index i

theorem Located.transfer (h : Located n R k x y)
    (low : 128≤R) (m : PortArm.Marked (mark n R) (physical n) x f.desk.s c) :
    PortArm.Marked (mark n R) (physical n) y f.desk.s c := by
  refine ⟨m.directory.copy (fun i l _ => h.keep _ (by unfold mark at l;omega)),?_,
    m.root,(h.keep _ (by decide)).trans m.leader,(h.keep _ (by decide)).trans m.previous⟩
  intro i below
  exact (h.keep _ (by unfold owner mark;omega)).trans (m.painted _ below)

theorem Located.setup (h : Located n R k x y)
    (low : 128≤R) (m : PortArm.Marked (mark n R) (physical n) y f.desk.s c)
    (size : x.index 1=physical n) :
    SetUp (mark n R) (bank n R) (physical n) y := by
  refine ⟨by unfold mark;omega,by unfold mark bank;omega,h.tag,h.role,
    (h.keep _ (by decide)).trans size,?_⟩
  intro i b
  rw [m.directory.slots.addr _ b]
  have lt := m.directory.slots.bounded _ b
  unfold owner mark bank
  constructor <;> omega

theorem Located.safe (h : Located n R k x y) (low : 128≤R)
    (m : Pass (mark n R) (bank n R) (physical n) y z) :
    CutSafe n R x z := by
  refine ⟨⟨?_,m.val.trans h.val,m.field.trans h.field,m.res.trans h.res⟩,?_⟩
  · intro i l out
    exact (m.keep i (by omega) (by omega) (by omega) out).trans (h.keep i (by omega))
  intro i l u
  exact (m.keep i (by omega) (by omega) (by omega) (by unfold bank;omega)).trans
    (h.keep i (by omega))

theorem clippedBound {a : Desk F P} (hi : ∀ i∈a.shelf.axes,i<N) (kh : 2*k+1<N) :
    ∀ i∈(a.clip c (2*k) (2*k+1)).shelf.axes,i<N := by
  intro i m
  rcases entered m with e|e|old
  · omega
  · omega
  exact hi _ old

theorem recutRun (p : OpenPhase sc u f w)
    {U : ParityUnits.Units f.desk.s.g Nat} (fork : Fork U i j c)
    (wide : 128≤header t) (sp : Space t u x) (raw : Stored t u x (k::xs))
    (ar : Arena t u R x) (dim : x.index 1=physical u.n)
    (arm : PortArm.Marked (mark u.n R) (physical u.n) x f.desk.s c)
    (mouth : x.index 25=f.desk.s.mouth c)
    (hi : ∀ i∈f.desk.shelf.axes,i<physical u.n) (kh : 2*k+1<physical u.n)
    (old : Words u.n R x f.desk) :
    ∃ y, Runs sc u (recut t) x y (487*physical u.n+75) ∧ CutSafe u.n R x y ∧
      Words u.n R y (f.desk.clip c (2*k) (2*k+1)) := by
  obtain ⟨y,setup,facts⟩ := locateBothRun sc sp raw ar dim
  have l := (space ar wide).2.2
  have arms := facts.transfer l arm
  have prep := facts.setup l arms dim
  obtain ⟨z,run,after⟩ := sweepRun sc u prep
  have same : Same u.n R x y := by
    intro i bound _
    exact facts.keep i (by unfold bank at bound;omega)
  refine ⟨z,(setup.seq run).mono (by omega),facts.safe l after,?_⟩
  intro label m
  have bound := clippedBound hi kh label m
  exact (after.written label bound).trans (computedCorrect p fork arms (by unfold mark;omega)
    ((facts.keep _ (by decide)).trans mouth) facts.tip facts.bud (old.copy same hi) m bound)

#print axioms Located.transfer
#print axioms Located.setup
#print axioms Located.safe
#print axioms clippedBound
#print axioms recutRun

end PortRole
