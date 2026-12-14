import PortAtlasIssue
import PortOrderTagged
/-! Rebuild every role class, preserving true endpoint order and
selection of PP before PI; no basis-rank distinction needed. -/
namespace PortAtlas
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortRecordStart (Banks output roles)
open PortFreshBank (Space)
open PortScanArena (Arena Protected)
open StencilRelink (Buffer)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open StencilPort (header)
open PortLaunch.Records (base)
open ForestLine.Executable (Desk)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd}
open PortFreshBank (top)
open PortScanArena (mark)
open PortChart.Replay (Untouched hop jumped hopRun many manyRun)
variable {u : Input F P} {i j p q n m R : Nat}
open PortRole (Plan Rebuilt rebuild task)
open PortLaunch.Records (ptr Item)
open PortSeedPair (floor plant pad)
open PortScanTariff (packet)
open PortCold (Sealed)
variable {a : Desk F P} {prior : Request t price D x}
open PortLaneProofBill (orient)
open PortClockShift (snapshot snapshotRun pair)
variable {e : Nat×Nat} {v w : Ctrl F P}
open ParityPrice (Lex half)
open PortRole (bank bits armAt)
open PortClockShift (code shifted halve atHalf sweepRun delta cache)
open PortAtlasShift (role)
variable {δ : Lex P}
open PortClip (Circuit Tags)
open ForestLine.Executable (Frontline)
open PortChart.Exit (Books)
open PortPulse (Archive)
open PortLedger (Record)
open BoardCalendar (Log)
open PortPivot (Bid)
open PortRoster (Roster)
variable {J : Type} {A : J→Nat→F} {rs : List J} {E xs : List Nat}
  {f : Frontline F P} {s : FiveStore.Store F} {d : Bid} {S : Labels}
  {r : Roster} {book : PortPrefix.Book F P} {rec : Record}
  {q₀ : Log F P} {ac : Archive} {w₀ : Books P} {sc : Scalars P}
open PortScanRecovered (labels roster)
open PortOrder (Order)
open PortLaunch (orderedR orderedC canonicalAxes)
open ParityGuard (Closed)
open PortZero (post)
open PortChart.Exit.Sweeper (Clear)
open PortClip (noted)
open BoardCalendar (Sample)
open PortOuterDebit (put)
variable {orig : Ctrl F P}
variable {c : Cycle F P}
open FiveScanOuter (Snapshot Chain Step)
open PortPrefix (Certified Extends size)
open PortLedger (UniqueIn)
open PortBill (lines)
open PortClip (Linked)
open PortFreshLog (Stock)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortZeroBill (note)
variable {boot : PortRosterBootPC.Ready t price D orig} {b : Cycle F P}
open PortOrder (Bridge Branch ReadFrame contact)
open PortClockShift (Stable)
variable {lft rgt : Nat}


def screen (t : Table) := rebuild t ;;ₚ PortOrder.probe t

structure Scanned (t : Table) (D : Job F P) (orig : Ctrl F P) (c : Cycle F P)
    (rec : Record) (x : Ctrl F P) : Prop extends Panel t D orig c rec x where
  high : x.index 97=orig.index 2+24*D.N
  answer : PortZero.answer x=(post c.desk).map (PortScanLift.edge (base t D))

theorem Panel.stay (h : Panel t D orig c rec x) (wide : 128≤header t)
    (g : Bridge D.u.n (orig.index 2) x y) : Panel t D orig c rec y := by
  have p := g.protect (u:=D.u) wide
  have lb : 100≤orig.index 2 := by have := h.plan.span wide;omega
  have lim : 108≤PortOrder.room D.u.n (orig.index 2) := by
    have := D.positive;unfold PortOrder.room physical;omega
  have old := h.actual
  have active : Actual t D orig c rec y := by
    apply old.keep p
    intro k l r
    unfold mark at l r
    exact g.early (by omega) (by unfold PortOrder.room;omega)
  refine ⟨active,⟨active.arena,active.prepared.loaded.space,active.prepared.resident.buffer.live.factors.dim,
    active.prepared.resident.data,h.plan.layout,g.words lb h.plan.words,?_⟩,
    p.signed old.arena h.signed,h.order,h.oriented,h.matrix,h.bare,h.room⟩
  exact g.payload h.plan.payload

theorem Panel.screenRun (h : Panel t D orig c rec x) (wide : 128≤header t) :
    ∃ y,Runs D.sc D.u (screen t) x y (36*D.N*packet t D.u.n) ∧ Scanned t D orig c rec y := by
  obtain ⟨v,tr,e,f,bank,_,_⟩ := h.plan.rebuildRun wide
  have g := f.protect wide
  have plan := h.plan.after wide f bank
  have old := h.actual
  have kept : Actual t D orig c rec v :=
    old.keep g (fun i l r=>f.stays wide old.arena i l (by unfold mark PortScanArena.dynamic at *;omega))
  have p : Panel t D orig c rec v :=
    ⟨kept,plan,g.signed old.arena h.signed,h.order,h.oriented,h.matrix,h.bare,h.room⟩
  have b := kept.prepared.resident
  obtain ⟨y,u,m,ans⟩ := PortOrder.event D.sc wide plan b.banks.manifest h.order
    kept.session.armed.ready.live h.oriented bank b.buffer (by
      rw [←show c.log.desk=c.desk from kept.session.desk];exact kept.prepared.matrix)
  have lo := h.plan.span wide
  refine ⟨y,(e.seq u).mono ?_,p.stay wide m,?_,ans⟩
  · rw [Nat.mul_assoc 20,Nat.mul_assoc 16,Nat.mul_assoc 36]
    omega
  exact (m.low (by omega) (by decide) (by decide)).trans bank.high

theorem Scanned.positions (h : Scanned t D orig c rec x)
    (f : post c.desk=some (lft,rgt)) :
    ¬test x (.le 92 1) ∧ 128≤base t D ∧
    PortZero.answer x=some (ptr (base t D) lft,ptr (base t D) rgt) ∧
    x.index (ptr (base t D) lft+1)=lft ∧ x.index (ptr (base t D) rgt+1)=rgt := by
  have e := h.answer
  rw [f] at e
  have win : PortZero.answer x=some (ptr (base t D) lft,ptr (base t D) rgt) := e
  have l92 : x.index 92=ptr (base t D) lft := by
    unfold PortZero.answer PortZero.pair at win
    split at win
    · contradiction
    exact congrArg Prod.fst (Option.some.inj win)
  have low := PortLaunch.Records.apart t D
  have n : 64≤D.N := by unfold Job.N;have := D.positive;omega
  obtain ⟨l,r,_⟩ := contact h.actual.session.armed.ready.live f
  have a := h.plan
  exact ⟨by change ¬x.index 92≤x.index 1;rw [l92,h.plan.dim];unfold ptr base;omega,
    by unfold base;omega,win,(a.payload.read lft (a.layout.symm.subset l)).2.1,
      (a.payload.read rgt (a.layout.symm.subset r)).2.1⟩

theorem Scanned.zero (h : Scanned t D orig c rec x)
    (f : post c.desk=none) : test x (.le 92 1) := by
  have win := h.answer
  rw [f] at win
  unfold PortZero.answer PortZero.pair at win
  split at win
  · change x.index 92≤x.index 1;omega
  contradiction

#print axioms Panel.screenRun
end PortAtlas
