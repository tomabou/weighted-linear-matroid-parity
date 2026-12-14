import PortOrderContact
import PortRoleCircuit
/-! Once a contact exists, load both raw labels and the actual role of
the target. Neither the PP/PI classification nor the tester's branch is
a continuation premise. -/
namespace PortOrder
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read physical
open PortChart.Replay (hop hopRun jumped)
open PortPivot (phase2 lead trail)
open PortBill (physical)
open PortLaunch.Records (base ptr)
open TensorBlocks (Table)
open StencilPort (header)
open PortScanArena (Arena)
open ParityPriceDigits (count)
open PortRoster (Slot)
open ParityGuard (Role)
open ForestLine.Executable (Desk)
open FiveScanIndex (Tree items depth)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortZero (lanes audience root)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6700
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
    {i j k l n m h b d s p q N R : Nat}

open PortChart.Replay (Untouched)
open PortFreshBank (Space)
open PortRole (bank Words)
open PortClockShift (code)
open PortRecordBank (top)

open PeelArray (Block)
variable {xs ys : List Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {D : Job F P} {a : Desk F P} {trees : Trees}

open PortController (span)
variable {row : Bool} {φ : Role}

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

open PortRole (Plan task)
open PortScanArena (Protected)
open PortRecordStart (Banks Payload)
open PortZero (Queue Market Hold)

open PortLaunch (orderedR orderedC canonicalAxes)
open PortRecordBank (start)
open PortDeadlineMerge (key)
open PortZero (Account Encoding)
open BoardCalendar (Sample)
open FiveStore (Store eval)
open StencilRelink (Buffer)
open FiveBound (width)
open StencilStartup (directory)
variable [DecidableEq P] {s : Store F}

open PortRole (Primed afterDesk)
open PortDiscoveryWake (Lit)
open ParityRectRun
open PortPrimePC (Landed)
open ParityPrice (Lex)
open PortScanArena (mark)
variable {price : Cmd} {orig : Ctrl F P} {prior : PortRosterBootPC.Ready t price D orig}
  {δ : Lex P}
open PortClip (risingDesk risingBook born purse Circuit pending)
open PortRisenCalendar (Second)
open PortScanRecovered (labels roster pool)
open PortOuterDebit (put)
open PortZeroBill (log)
open PortChart.Exit.Sweeper (Clear)
open PortZero (post)
open PortClockShift (Stable)
open ForestLine.Executable (Shelf)
open PortClip (capture)
variable {lft rgt : Nat}

def color := capture ;;ₚ look

structure Tagged (h : Observed prior δ x i j trees) (y : Ctrl F P) (lft rgt : Nat) : Prop where
  next : Next h y
  license : Plan t D (orig.index 2) (afterDesk prior δ i j) y
  signed : Signed D y
  raw : PortClockShift.pair y=(lft,rgt)
  ready : ¬test y (.le 92 1)
  one : y.index 37=1
  branch : Branch (afterDesk prior δ i j) lft rgt (y.index 36)
  keep : ReadFrame x y
  high : y.index 97=orig.index 2+24*D.N
  clock : (sheet h).timed D.sc=some 0

theorem colorRun (wide : 128≤header t) (h : Observed prior δ x i j trees)
    (f : post (afterDesk prior δ i j)=some (lft,rgt)) :
    ∃ y,Runs D.sc D.u color x y (263*D.N+13) ∧ Tagged h y lft rgt := by
  have live := h.circuit.session.armed.ready.live
  have lo := (PortRole.space h.circuit.arena wide).2.2
  obtain ⟨_,right,kind⟩ := contact live f
  obtain ⟨nz,base128,win,l,r⟩ := h.positions f
  obtain ⟨z,e,fr,pair,phase⟩ := h.fresh.captured wide base128 win l r
  have read : z.index 107=rgt := congrArg Prod.snd pair
  have short := h.circuit.prepared.loaded.stock.high rgt right
  obtain ⟨y,c,g,r36,r37⟩ := lookRun D.sc D.u
    ((fr.keep 1 (by decide)).trans h.dim)
    ((fr.keep 97 (by decide)).trans h.high) lo (by rw [read];exact short)
  have keep := joinFrame fr g
  have a := (g.safe D.u.n (orig.index 2)).circuit wide phase
  have duty := keep.protect wide D.u (orig.index 2)
  refine ⟨y,(e.seq c).mono (by unfold physical Job.N;omega),a,keep.plan wide h a,
    duty.signed h.circuit.arena h.signed,g.pairEq.trans pair,?_,r37,?_,keep,
    (keep.same 97 (by decide) (by decide) (by decide) (by decide)).trans h.high,
    h.now (by rw [f];simp)⟩
  · change ¬y.index 92≤y.index 1
    rw [keep.same 92 (by decide) (by decide) (by decide) (by decide),
      keep.same 1 (by decide) (by decide) (by decide) (by decide)]
    exact nz
  rw [r36,read,fr.keep _ (by unfold bank;omega),h.words rgt right]
  exact kind

theorem Tagged.relocate {h : Observed prior δ x i j trees}
    (m : Tagged h y lft rgt) (dest : Nat) : Tagged h (jump y dest) lft rgt := by
  have a : Next h (jump y dest) :=
    m.next.keep ⟨fun _ _ _ _=>rfl,fun _ _=>rfl,fun _ _ _=>rfl,rfl⟩ (fun _ _ _=>rfl)
  have b := m.license
  exact ⟨a,⟨a.arena,a.prepared.loaded.space,b.dim,b.sides,b.layout,b.words,⟨b.payload.small,fun a e=>b.payload.read a e⟩⟩,
    m.signed.move rfl,m.raw,m.ready,m.one,m.branch,⟨m.keep.same,m.keep.val,m.keep.field,m.keep.res⟩,
    m.high,m.clock⟩

theorem Tagged.pp {h : Observed prior δ x i j trees}
    (m : Tagged h y lft rgt) (k : test y (.le 36 37)) :
    (afterDesk prior δ i j).meet=some (lft,rgt) := by
  change y.index 36≤y.index 37 at k
  rw [m.one] at k
  exact (m.branch.resolve_right (fun e=>by have := e.1;omega)).2

theorem Tagged.pi {h : Observed prior δ x i j trees}
    (m : Tagged h y lft rgt) (k : ¬test y (.le 36 37)) :
    (afterDesk prior δ i j).meet=none ∧ (afterDesk prior δ i j).discover=some (lft,rgt) := by
  change ¬y.index 36≤y.index 37 at k
  rw [m.one] at k
  exact (m.branch.resolve_left (fun e=>by have := e.1;omega)).2

#print axioms colorRun
#print axioms Tagged.relocate
#print axioms Tagged.pp
#print axioms Tagged.pi
end PortOrder
