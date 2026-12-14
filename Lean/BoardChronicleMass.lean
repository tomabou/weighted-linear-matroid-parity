import BoardChronicleTiles
namespace PortChart.Exit.Chronicle
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open PortController (grand)
open FiveRoundsLedger (Family below nodes kids)
open PortLedger (Forest Valid Record cuts FamilyDrop)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
variable {F P : Type} [IntModule P] [LE P] {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w v : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y a b g : Nat} {L : List Nat} {f : Family} {d : Record} {label : Nat→Nat}
variable [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D r t : Nat} {c : Cutout}
open PortPivot ParityLayout ParitySenderTrack
open ForestLine.Executable (Cutout)
local notation "At" => s.desk.s.g.block
local notation "Gate" => s.desk.s.gate
local notation "Span" => c.keys s.desk.s.g.block
local notation "New" => w.folder s.desk c t b
local notation "K" => Desk.spare w.cs
open PortLedger (Outside Valid Record UniqueIn)
open PortPulse (Calls pause active make)
open FiveScanOuter (Chain)
variable {o : PortLedger.Outside} {prior : Calls} {δ : Lex P} {new : Record}
open Station (forgetKey)
open BoardCalendar (Log)
variable {z : Frontline F P} {l₀:Log F P} {q:Pocket F P} {a₀:RoundState sc u s w routes storage}
open BoardCalendar (Sample Adjust)
open BoardWalk
open Station (doorRead splitKey splitPool)
local notation "TQ" => tileRequest u s w routes storage k

theorem tileLimit (old:RoundState.Release a₀ l₀ δ t b k q) (event:RoundState.Trigger a₀ δ)
    (same:l₀.desk=s.desk) :
    (TQ).units.length≤grand u := by
  have h:=a₀.mounted.st
  have mk:=old.mature.1
  have pay:=old.mature.2.1
  have stock:=a₀.mounted.stock
  have words:=(a₀.prior.main.read h.escrow.toNetwork h.ports).words
  have door:=(h.throughSigned mk pay stock.cab words).1
  have next:=h.advance event.closed event.timed event.pos
  obtain ⟨_,_,clean,cal⟩ := h.paidRefresh same stock.cab stock.vault stock.prior
    event.closed event.timed event.pos mk pay old.mature.2.2
  have paid:=h.paidStock next stock
  have car : Station.Carriers h k := by
    intro i mi active ax
    have acts := next.refreshed.carriers (q:=(TQ)) (pool:=splitPool u w k routes) (xs:=[]) (p:=0)
      mk pay a₀.even clean cal paid.cab.top
    rcases acts i mi active ax with flat|⟨j,n⟩
    · exact .inl ⟨flat.small,flat.keys,flat.bare⟩
    exact .inr ⟨j,n.key,n.owned,n.home,n.clear⟩
  let labels:=(List.range (grand u)).map (fun i=>splitKey u w k (2*i))
  have len:labels.length=grand u:=by simp [labels]
  rw [←len]
  apply PortLedger.placed
  refine ⟨Parts.once door.nd,?_⟩
  intro z mz
  obtain ⟨i,mi,rfl⟩:=List.mem_map.mp mz
  obtain ⟨ml,ff⟩:=List.mem_filter.mp mi
  obtain ⟨axis,on⟩:=door.reach _ ml
  rcases car i axis on (_root_.of_decide_eq_true ff).1 with flat|⟨j,n⟩
  · exact List.mem_map.mpr ⟨i/2,List.mem_range.mpr flat.small,
      (flat.keys _ (by omega : 2*(i/2)/2=i/2)).trans (flat.keys _ rfl).symm⟩
  have mj:=List.mem_of_mem_erase n.key
  obtain ⟨p,np⟩:=(a₀.folios.stored j mj).1.occupied
  obtain ⟨word,occ,_⟩:=a₀.prior.main.stored _ mj p np
  obtain ⟨y,_,real,sub⟩:=occ p (List.mem_cons_of_mem _ word.here)
  have yes := sub j mj ((a₀.folios.stored j mj).1.inner p np)
  have lo:y/2<grand u:=by
    rw [graph,PortController.fullLabels u a₀.even,List.mem_range] at real
    have:=PortController.totalColumns u a₀.even
    omega
  have pair:=h.escrow.real j mj _ (PortLaunch.fullPair a₀.even lo)
  change w.sets j (2*(y/2))=w.sets j (2*(y/2)+1) at pair
  have low:w.sets j (2*(y/2))=true:=by
    have side:y=2*(y/2) ∨ y=2*(y/2)+1:=by omega
    grind only
  exact List.mem_map.mpr ⟨y/2,List.mem_range.mpr lo,
    (n.home _ (cabin_iff.mpr (.inl low))).2.2.trans (n.home _ n.owned).2.2.symm⟩

open PortBill (physical)
theorem squareBound (legal:u.Legal) (small:r≤g) (mass:g≤grand u) :
    200*(r+1)^2 ≤ 7*PortBill.physical u.n*g+17*PortBill.physical u.n := by
  obtain ⟨_,room⟩:=PortBill.dimensions legal.1 legal.2.1
  rw [←PortEpoch.dimension] at room
  have le : 200*r≤7*PortBill.physical u.n := by omega
  have high:=Nat.mul_le_mul le small
  have pos : 64≤PortBill.physical u.n:=by
    have :=Nat.lt_of_lt_of_le legal.1 legal.2.1
    unfold PortBill.physical;omega
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, ←Nat.mul_assoc]
  omega

#print axioms tileLimit
#print axioms squareBound
end PortChart.Exit.Chronicle
