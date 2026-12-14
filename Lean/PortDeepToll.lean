import PortChartSignedHandoff
import PortDeepRun
namespace PortDeep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Desk Frontline Book)
open PortArm (owner slot Directory)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortChart.Exit (Books velocity)
open PortScanArena (mark Arena)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortScrub (Start atStep atRun roles tags)
open PortClockShift (code)
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
open ParityGuard (Role)
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}
open PortChart.Exit (Network Ports reverseRole)
open PortChart.Exit.Reopen (H)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (mirror)
open PortGauge.Trim.Yard.Files.Repair (Mirror role)
open PortRefresh.Raw (decode decodeCode changeRaw)
open PortClockShift (changeOne)
open PortGauge.Trim.Yard.Files.Repair (Registry Root readCmd readRun readFee)
open PortGauge.Trim.Yard.Files.Repair (Ready)
open PortGauge.Trim.Yard.Files (priceAt)
open FiveStore (Store)
variable {b : Desk F P} {labels : Nat→Option Nat} {rr : PortRoster.Roster}
  {book : Books P} {num past : Nat→Nat} {st : Store F}
open PortEpoch.Later (Live Toll)
open PortChart.Exit.SignedSweep (Pulse Flags)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {e₁ : Store F} {X₁ : PortPrefix.Book F P} {g₁ : Live t sc u X₁ x}

theorem intact {X : PortChart.Exit.RoundState.Rotor.Sheet F P}
    (q : Pulse t u R x y st rr X b labels num past δ)
    (i : Nat) (lo : base (vault u.n R) (physical u.n)≤i)
    (hi : i<base (vault u.n R) (physical u.n)+2*physical u.n) :
    y.value i=x.value i := by
  obtain ⟨u₀,u₁,p,shield,_,_,prog⟩:=q.seen
  obtain ⟨z,p₀,cap⟩:=p.trace
  obtain ⟨z',p₁,_,h,m⟩:=prog.trace
  have n:=h.bank.space.nonzero
  have v:=h.bank.space.upper
  have room:=h.plan.arena.above
  have g₀:=PortScanArena.below t u
  have order:=PortScanArena.order t u
  have big:=Nat.mul_le_mul_left (physical u.n) n
  rw [Nat.mul_comm (physical u.n) 64] at big
  unfold base at lo hi
  refine (m.untouched i (by omega) (by omega) ?_ (by unfold PortShadow.base;omega)).trans ?_
  · intro k m₀
    have l:=(h.bank.interval m₀).2.1
    unfold PortSignedCap.exclude;omega
  rw [p₁.val,(shield.parked _ (.inr ⟨by omega,by omega⟩)).2,cap.vals _ (by omega),p₀.val]

theorem previous (q : Toll g₁ y z e₁ δ)
    (old : Exact u.n g₁.R x g₁.X.line.desk g₁.X.book) :
    Exact u.n g₁.R y g₁.X.pre.line.desk g₁.X.book := by
  have path := q.scan.path.structural.2.2.2.1
  intro i mi
  have m : i∈g₁.X.line.desk.shelf.axes := path ▸ mi
  have bound:=g₁.axes m
  have e (j : Nat) (a : j=ptr (base (vault u.n g₁.R) (physical u.n)) i ∨
      j=ptr (base (vault u.n g₁.R) (physical u.n)) i+1) : y.value j=x.value j :=
    (intact (R:=g₁.R) q.hit.device j (by unfold ptr at a;omega)
      (by unfold ptr at a;omega)).trans (congrFun q.scan.value _)
  rw [←old _ m,key,key,e _ (.inl rfl),e _ (.inr rfl)]

theorem tollRun (q : Toll g₁ y z e₁ δ)
    (old : Exact u.n g₁.R x g₁.X.line.desk g₁.X.book) :
    ∃v,Runs sc u (program t) y v (1320*physical u.n+92) ∧
      Frame y v g₁.R u.n ∧
      Exact u.n g₁.R v (g₁.X.pre.shift δ).line.desk (g₁.X.pre.shift δ).book := by
  obtain ⟨_,_,_,_,_,_,prog⟩:=q.hit.device.seen
  have station:=q.reloaded.ready.state.mounted.st
  exact run sc prog.ready prog.wide station.escrow.toNetwork station.ports
    q.hit.device.view (previous q old) prog.date

#print axioms intact
#print axioms previous
#print axioms tollRun

end PortDeep
