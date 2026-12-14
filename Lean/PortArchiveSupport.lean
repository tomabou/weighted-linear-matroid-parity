import PortArchiveExact
/-! Frame after physical reader materialisation: semantic shadows, both retained-route banks,
and ordered strips remain on the same concrete controller. -/
namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortChart.Exit (Library signedNotes indexWords)
open PortGauge.Reroll (control)

open PortSeat (Locked handle depot)
open PortShadow (Signed)
open PortStrips (Board)
open PortGauge.Reroll (controlEq)
open PortChart.Exit.Reopen (bud)

theorem Made.upper (p : Made t u R x y h s rr routes f past) (wide : 128≤header t) :
    128≤R ∧ control t u.n+17≤PortStrips.base u.n R := by
  have low:=(p.ready.plan.geo wide).2.2.2
  have a:=PortScanArena.order t u
  have b:=p.ready.plan.arena.above
  have c:=p.ready.bank.space.nonzero
  have d : archive t u.n=header t+8+12*physical u.n+2 := rfl
  unfold PortStrips.base
  rw [controlEq]
  omega

theorem Made.band (p : Made t u R x y h s rr routes f past) (wide : 128≤header t)
    (i : Nat) (hi : PortStrips.base u.n R≤i) : y.index i=x.index i := by
  obtain ⟨low,above⟩:=p.upper wide
  have b := p.ready.plan.geo wide
  unfold PortStrips.base at hi above
  exact p.frame.same _ (by omega) (by omega) (by omega) (by omega)

theorem Made.locked (p : Made t u R x y h s rr routes f past) (wide : 128≤header t)
    (ok : h.Contact sc u) (l : Locked x u.n R h.ledger routes) :
    Locked y u.n R h.ledger routes := by
  have hi:=p.ready.bank.space.upper
  have bound : ∀k∈h.ledger.cs,bud h.ledger k<physical u.n :=
    fun k m=>p.ready.plan.bound _ (PortGrowth.donor ok.phase.base.escrow.layout (i:=k) m)
  apply l.transfer bound
  · intro j x _
    exact p.band wide _ (by unfold handle at x;unfold PortStrips.base;omega)
  · intro j x _
    exact p.band wide _ (by unfold depot at x;unfold PortStrips.base;omega)

theorem Made.signed (p : Made t u R x y h s rr routes f past)
    (old : Signed u.n R x h.front.desk h.ledger) : Signed u.n R y h.front.desk h.ledger := by
  intro i m
  have z := p.ready.bank.space.nonzero
  have a := old i m
  unfold PortDeadlineMerge.key PortLaunch.Records.ptr PortShadow.base at a ⊢
  rw [p.frame.prices _ (by omega),p.frame.prices _ (by omega)]
  exact a

theorem Made.board (p : Made t u R x y h s rr routes f past) (wide : 128≤header t)
    (old : Board t u R h.front.desk x) : Board t u R h.front.desk y :=
  old.copy (fun _ l _=>p.band wide _ l)

theorem Made.present (p : Made t u R x y h s rr routes f past) :
    y.index 1=physical u.n ∧ Space t u y ∧ Arena t u R y :=
  ⟨p.ready.plan.size,p.ready.plan.space,p.ready.plan.arena⟩

#print axioms Made.upper
#print axioms Made.band
#print axioms Made.locked
#print axioms Made.signed
#print axioms Made.board
#print axioms Made.present

end PortEpoch.Physical.Reader
