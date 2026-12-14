import PortAtlasStrict
/-! Physical PI wake: the raw pair returned by the matcher drives the
role and predecessor changes, not merely a logical recognition proof. -/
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

variable {boot : PortRosterBootPC.Ready t price D orig}

def bornAt (h : PortOrder.Observed boot δ x i j trees) : Cycle F P :=
  ⟨(PortClip.born boot δ).rising i j,PortClip.risingDesk boot δ i j,PortClip.risingBook boot δ j,
    PortClip.purse boot δ,PortOrder.ledger h,PortScanRecovered.pool orig t D⟩

theorem start (h : PortOrder.Observed boot δ x i j trees) :
    Pending t D orig (bornAt h) x := by
  refine ⟨h.fresh,h.toPrimed.panel,h.signed,PortOrder.current boot δ i j,
    PortOrder.oriented boot δ i j,?_,fun _=>rfl,vaultBound boot⟩
  change (PortLaunch.desk D.u D.sc t orig).shelf.M=_
  rw [boot.toSorted.panel]

theorem Panel.rise (h : Pending t D orig c x) (wide : 128≤header t)
    (win : pair x=(i,j)) (no : c.desk.meet=none) (disc : c.desk.discover=some (i,j)) :
    ∃ y,Runs D.sc D.u (PortRole.rise t) x y (886*D.N+159) ∧
      Noted t D orig (c.wake i j) y ∧ BoardCalendar.History D.sc c.log (c.wake i j).log ∧
      (c.wake i j).desk.stock<c.desk.stock := by
  obtain ⟨y,r,f,m,words,hist,smaller,_⟩ :=
    PortRole.riseRun h.actual wide h.clear win no disc (h.bare _) h.plan.words
  have lo := baseLo t D wide
  have rest (i) (b : 100≤i) (l : i<orig.index 2) : y.index i=x.index i :=
    f.keep i (by omega) (by unfold mark;omega) (by unfold bank;omega)
  have b := m.prepared
  refine ⟨y,r,⟨m,⟨m.arena,b.loaded.space,b.resident.buffer.live.factors.dim,b.resident.data,
    h.plan.layout,words,h.plan.payload.small,?_⟩,?_,⟨h.order.rows,h.order.cols⟩,h.oriented,h.matrix,
    h.bare,h.room⟩,hist,smaller⟩
  · intro k live
    have old := h.plan.payload.read k live
    obtain ⟨a,z⟩ := h.plan.payload.small k live
    refine ⟨(rest _ a (by omega)).trans old.1,(rest _ (by omega) z).trans old.2.1,?_⟩
    change PortIndexPacket.price y (ptr (base t D) k)=c.desk.s.g.h k
    unfold PortIndexPacket.price
    rw [f.val]
    exact old.2.2
  intro k live
  rw [f.val]
  exact h.signed k live

#print axioms start
#print axioms Panel.rise
end PortAtlas
