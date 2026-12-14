import PortAtlasLoop
/-! Final PC relocation and the one additional unconditional jump.
No synthetic visits are introduced to pay for this last instruction. -/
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
open PortPrefix (spent diff)
variable {q₁ q₂ q₃ : PortPrefix.Book F P}


theorem Panel.relocate (h : Panel t D orig c rec x) (wide : 128≤header t) (dest : Nat) :
    Panel t D orig c rec (jump x dest) :=
  h.read wide ⟨fun _ _ _ _ _=>rfl,rfl,rfl,rfl⟩
    (h.actual.keep ⟨fun _ _ _ _=>rfl,fun _ _=>rfl,fun _ _ _=>rfl,rfl⟩ (fun _ _ _=>rfl))

theorem Finale.relocate (h : Finale t D orig q₁ c x i j) (wide : 128≤header t) (dest : Nat) :
    Finale t D orig q₁ c (jump x dest) i j :=
  ⟨⟨h.atHit.toPanel.relocate wide dest,h.atHit.raw,h.atHit.one,h.atHit.branch,h.atHit.high⟩,
    h.pair,h.valid,h.grows,h.size,h.whole⟩

theorem Finale.pay (h : Finale t D orig q₁ c x i j) (cert : Certified D.u.m D.u.n q₁)
    {budget : Nat} (cap : PortScanTariff.price t 169≤budget) (deg M : Nat) :
    charge t D q₁ c.ledger + 1 ≤
      PortBill.cost (diff (spent D.u.n c.ledger) (spent D.u.n q₁)) (PortFuel.prices D.u.n budget deg M) := by
  let b := diff (spent D.u.n c.ledger) (spent D.u.n q₁)
  have m : amount D q₁<amount D c.ledger :=
    (PortPrefix.progress D.positive cert h.valid h.grows).2 h.size
  have pos := Nat.mul_pos (show 0<amount D c.ledger-amount D q₁ from by omega)
    (show 0<packet t D.u.n by unfold packet;omega)
  have bound := PortScanTariff.pay t D.positive cap deg M b (Nat.le_refl _)
  refine Nat.le_trans ?_ bound
  change 168*(amount D c.ledger-amount D q₁)*packet t D.u.n+1≤
    169*(amount D c.ledger-amount D q₁)*packet t D.u.n + b.index
  rw [Nat.mul_assoc 168,Nat.mul_assoc 169]
  omega

#print axioms Finale.pay
#print axioms Finale.relocate
end PortAtlas
