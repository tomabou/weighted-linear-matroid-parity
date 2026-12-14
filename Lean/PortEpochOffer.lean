import PortEpochMaterialized
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A placed real reader has the stated handoff and resource allotment
after a literal unconditional jump, including the exact issuer PC. -/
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


open PortGauge.Trim.Yard.Files (Stage zeroCell)
open PortGauge.Trim.Yard (vault roof)
open PortGauge.Trim.Yard.Files.Repair (Preserved)
open PortSeat (Hooks Locator)
open PortChart.Exit.Chronicle (carried)


open PortShadow (Only base)
open PortGauge.Trim.Yard.Files.Repair (rearm rearmFee)
open PortGauge.Trim.Yard (allocate)
open PortGauge.Trim.Yard.Ink (Dossier Dormant)
open PortGauge.Trim (Shadow)
open PortFreshBank (top)
open PortScanArena (Arena)
open ParityRectRun (jump)


open ParityRectRun
open PortReplayAt (Installed invoke)
open PortController (step)
variable {pc extra : Nat} {pre onset full : Program}

theorem Offer.jump (p : Offer t u R x y h s routes) (pc : Nat) :
    Offer t u R x (ParityRectRun.jump y pc) h s routes := by
  refine ⟨⟨p.frame.alloc,p.frame.keep,p.frame.result⟩,p.live,
    ⟨p.arena.above,p.arena.safe,p.arena.first,p.arena.last⟩,?_,p.cash,p.hooks,
    ⟨p.loc.route,p.loc.support⟩⟩
  obtain ⟨L,m,a⟩:=p.slots
  refine ⟨L,m,?_,⟨a.dormant.lo,a.dormant.hi,a.dormant.off,a.dormant.room⟩,
    a.order.copy (fun _ _ _=>rfl),a.old,a.ptr,a.data,a.len⟩
  obtain ⟨q,b,c⟩:=a.slots
  refine ⟨q,⟨?_,b.begin,b.finish,b.dest,b.separate,b.empty,b.slots⟩,
    ⟨c.limit,c.space,c.first,c.second,c.bits,c.valid⟩⟩
  have d:=b.deck
  refine ⟨d.p,d.d,d.finish,?_,d.apart,d.marks,d.roles,d.words⟩
  intro i e
  have v:=d.raw i e
  exact ⟨v.low,v.gap,v.price,v.markCell,v.marked,v.left,v.right⟩

theorem Offer.place (p : Offer t u R x y h s routes)
    (free : PortTwin.Vacant (FiveStore.eval s) h.board.newGates)
    (lo : control t u.n+17≤R) (pos : y.pc=addr onset) :
    Staged t u h s R false onset x y :=
  ⟨p.frame,p.live,pos,free,p.arena,lo,p.slots,p.cash⟩

theorem pays (pos : 0<n) (room : 5532≤extra) :
    1+fee n+331*mass n ≤ extra*mass n := by
  have q:=FiveBound.width_pos pos
  have a:=Nat.mul_le_mul_left (physical n) (Nat.le_mul_of_pos_right (physical n) q)
  have big:=Nat.mul_le_mul_right (mass n) room
  have low : 0<physical n := by unfold physical;omega
  have ge:=Nat.mul_pos low low
  unfold mass at *
  unfold fee
  omega

#print axioms Offer.jump
#print axioms pays
end PortEpoch.Physical.Reader

