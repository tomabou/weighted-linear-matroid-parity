import PortEpochAliasReceipt
import PortEpochJournaled
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Refresh only the ephemeral free-pair queue on the way OUT of a
signed epoch. Neither chronological record nor the store log is reset.
Everything read by the two predecessor walks remains resident. -/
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

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)


open PortChart.Exit (Library signedNotes indexWords)
open PortOwnerView (View)
variable {d₀ : Desk F P} {ds : Nat→Option Nat}

open PortGauge.Trim.Yard.Files (Stage zeroCell)
open PortGauge.Trim.Yard (roof)
open PortGauge.Trim.Yard.Files.Repair (Preserved rearm rearmFee)
open PortSeat (Hooks Locator)
open PortShadow (Only Signed base)
open PortChart.Exit.Reopen (bud)
open PortStrips (Board)
open PortGauge.Reroll (controlEq)

open PortFreshBank (top)
open PortGauge.Trim.Yard.Files (mirror)
variable {ms : Nat→Option Nat}

theorem Reload.high (c : PortFreshBank.Frame t u x y) (d : Zone t u R x)
    (j : Nat) (l : R≤j) : y.index j=x.index j := by
  have a:=d.floor
  have b:=d.large
  have e:=d.pool
  have f:=d.roster
  have g:=d.start
  exact c.same j (by omega) (by omega)

theorem Reload.files (c : PortFreshBank.Frame t u x y) (d : Zone t u R x)
    (j : Nat) (l : vault u.n R≤j) : y.index j=x.index j :=
  Reload.high c d j (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans d.ceiling l))

theorem Reload.plan (c : PortFreshBank.Frame t u x y) (v : Plan t u R x rr a) :
    Plan t u R y rr a := by
  have d:=zone v
  have f:=PortFreshBank.before t u
  have l:=v.arena
  have z:=f.1
  have h:=f.2.1
  have k:=f.2.2.1
  have under : header t+1<PortFreshBank.base t u := by omega
  have low : 49<top t u := by unfold top;omega
  refine ⟨⟨l.above,by rw [c.low _ (by omega) under];exact l.safe,
    (c.same _ (by omega) (by omega)).trans l.first,
    (c.same _ (by omega) (by omega)).trans l.last⟩,c.space v.space,
    (c.low _ (by decide) (by omega)).trans v.size,
    v.dir.copy ?_,c.encoded v.encoded,v.sides,v.clear,v.bound,?_,?_⟩
  · intro i q _; exact Reload.high c d i (by unfold mark at q;omega)
  · intro i q
    rw [Reload.high c d _ (by unfold PortRole.bank;omega)]
    exact v.words i q
  intro i m
  unfold PortDeadlineMerge.key
  rw [c.val]; exact v.prices i m

theorem Reload.authority (c : PortFreshBank.Frame t u x y) (d : Zone t u R x)
    (b : Authority x u.n R (vault u.n R) w a ms f past) :
    Authority y u.n R (vault u.n R) w a ms f past := by
  have v:=d.ceiling
  have l:=d.large
  have e:=d.roster
  have f:=d.pool
  have r:=d.start
  refine ⟨⟨b.distinct,b.short,b.inside,b.unique,?_,?_⟩,b.space,b.dir.copy ?_,b.link,b.keys.move ?_⟩
  · intro k m
    obtain ⟨lo,_,g,_⟩:=b.interval m
    refine (b.data k m).move (fun i h _=>Reload.files c d i (by omega)) (fun i h _=>Reload.files c d i (by omega)) ?_
    unfold PortGauge.Deck.value
    rw [c.val]
  · intro k m
    have q:=b.address k m
    exact ⟨(Reload.files c d _ (by unfold links;omega)).trans q.price,(Reload.files c d _ (by unfold links;omega)).trans q.left,
      (Reload.files c d _ (by unfold links;omega)).trans q.right⟩
  · intro i q _
    unfold mark at q
    exact Reload.high c d i (by omega)
  · intro i q _
    unfold mirror at q
    exact Reload.files c d i (by omega)


theorem Reload.ready (c : PortFreshBank.Frame t u x y) (v : Valid t u R x s rr w a ms f past) :
    Valid t u R y s rr w a ms f past := by
  have d:=zone v.plan
  refine ⟨Reload.plan c v.plan,c.buffer v.plan.space v.live,?_,⟨?_,?_⟩,Reload.authority c d v.bank⟩
  · intro i h
    rw [Reload.high c d _ (by unfold PortArm.Donor.bank mark;omega)]
    exact v.tags i h
  · exact (Reload.high c d _ (by unfold rootCell;omega)).trans v.reg.base
  exact (Reload.high c d _ (by unfold rootCell;omega)).trans v.reg.endAt

#print axioms Reload.ready
end PortEpoch.Physical.Reader
