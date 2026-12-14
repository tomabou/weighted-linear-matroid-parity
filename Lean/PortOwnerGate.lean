import PortOwnerParcelTurn

set_option linter.deprecated false
/-! Reconstruct the true orientation from the observed post-Schur Touch bit and issue the cap reheader. Only a single bounded row pass is charged per direct exposed seat. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart.Exit (Ports Plain Station graph Topology)
open PortChart.Exit.Reopen (Shell bud tip headKey block marker cabin cabin_iff Top)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortChart.Exit.Station (forgetKey)
open ParityConnectGate (Below Laminar)
variable {V C p : Nat} {g g₁ : Shelf F} {s : Frontline F P}
variable [Field F] [DecidableEq F]
open BoardCalendar (Log Calibration)
open BoardWalk (Tiles Legs)
open ForestLine.Executable (Roster)
open PortChart.Exit (Turnstile)
open PortChart.Exit.Station (dictionary remarks occupied)
variable [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {δ : Lex P} {z : Log F P} {q : Tiles} {xs : Legs}
  {r b : Nat} {pool : Nat→Roster}

variable (h : Station sc u s w) (mk : k∈w.cs)
  (pay : w.falling s.desk s.mark k=true)
  (same : (z.tick δ).desk=s.desk)
  (cal : Calibration z h.board k r b mk sc δ)

local notation "Z" => (z.openArm h.board k mk δ q pool r p xs)
local notation "Y" => (Desk.dim (Log.desk (Z)) (dictionary s w k q pool))
local notation "D" => (RebuildMove.bud h.board.w k)
local notation "B" => (s.desk.s.g.block D)
local notation "T" => (remarks z D s.mark q pool (occupied w k q.key))
local notation "A" => (Frontline.mk (Y) (T) (dictionary s w k q pool))
local notation "W" => (forgetKey w k)
local notation "ρ" => (splice s.desk d.s.g.block (picked (Y) (T)) (B))


namespace Arm
open BoardCalendar (Thread Inside Driven)
open PortChart.Exit.Station (splitKey splitPool Backed)
open ParityGuard (Role)
open PortSeat (Hooks)
variable {graph₀ : ParityBR.Graph Nat} {arrival : Nat} {row : Nat→Nat} {routes : Nat→List Nat}
variable (lay : Inside q graph₀ h.board k b)
  (arm : Thread (z.before h.board δ) h.board k b r mk sc δ q pool arrival p xs)
  (key : q.key=splitKey u w k) (pack : pool=splitPool u w k routes)


open PortChart hiding physical
open PortGauge.Trim.Yard (vault)
open PortSeat (handle)
open Page (Sources)
variable {S γ : Nat} {f past : Nat→Nat}
local notation "Task" => (Page.hand x u.n R S r γ p xs w k f)
local notation "Row" => (readAt x (physical u.n) (vault u.n R) w k)
local notation "Num" => (names (Y) (ρ) (T))
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

open RebuildRetire (retired)
open PortChart.Exit.Chronicle (FullSeat)
open PortClip (Live)
open PortRoster (Encoded Shows)
open PortSeat (Locked)
open PortGauge.Trim.Yard.Files (zeroCell priceAt)
variable {rr : PortRoster.Roster} {stock : List Nat} {st : FiveStore.Store F}
local notation "NN" => (physical u.n)
local notation "VV" => (vault u.n R)
local notation "DD" => ((VV)+8*((NN)*(NN)))
local notation "Corner" => (BoardCalendar.orient h.board k r b (q.mate q.t) mk)
local notation "Track" => (BoardCalendar.itinerary q h.board k b r mk)

def restore (t : Table) := orient ;;ₚ Page.command t
def rate (n d : Nat) := 18*physical n+16+Page.bill n d

structure Arrival (t : Table) (u : Input F P) (R S r γ p k : Nat) (xs : Legs)
    (stock : List Nat) (rr : PortRoster.Roster) (st : FiveStore.Store F)
    (x z y : Ctrl F P) (w : Books P) (f past : Nat→Nat) (routes : Nat→List Nat)
    (a d : Desk F P) (ms ds : Nat→Option Nat) (bill : List Nat) : Prop extends
    Handed t u R S r γ p k xs stock rr st z y w f past routes a d ms ds where
  moved : Moves x z (vault u.n R+8*(physical u.n*physical u.n)) (physical u.n)
  site : S=vault u.n R+8*(physical u.n*physical u.n) ∨ S=vault u.n R+8*(physical u.n*physical u.n)+3*physical u.n
  cost : bill=seats (physical u.n) w k (readAt z (physical u.n) (vault u.n R) w k)
  once : bill.Nodup
  actual : ∀i∈bill,FullSeat u w k i

include h mk pay same cal lay arm key pack
theorem arrive (e : AwakeView s.desk d s.mark ds)
    (app : Turnstile sc u (A) (W)) (top : Topology w)
    (paired : Paired w) (hist : Backed sc u s w routes)
    (parcel : Parcel t u R k x w d ds routes f past stock)
    (buffer : Live t u st x) (enc : Encoded t u rr x)
    (sides : Shows (NN) rr false (Y).shelf.rows (Y).shelf.cols)
    (stream : Stated x (DD) r b q.t (q.mate q.t) q.run)
    (touch : x.index 36≠0 ↔ ForestLine.Touch (retired h.board k mk).M r b)
    (pickedEnd : p=(Corner).2) (order : xs=(Track)) :
    ∃z₁ y S d₁ ds₁ bill,Runs sc u (restore t) x y (rate u.n (List.length bill)) ∧
      Arrival t u R S r (Corner).1 p k xs stock rr st x z₁ y w f past routes (Y) d₁ (T) ds₁ bill:=by
  have bound : ∀i∈s.desk.shelf.axes,i<(NN):=by rw [←e.shelf];exact parcel.bound
  have fit:=limits h mk same cal lay arm bound
  have short : q.run.length≤(NN):=by
    rw [←legLength (a₀:=h.board) q b r k mk,←order]
    exact fit.short
  obtain ⟨z₁,S,go,mv,site,registers⟩:=orientRun sc u q stream parcel.tall.1
    buffer.live.factors.dim short touch
  obtain ⟨hub,live,data⟩:=parcel.turned mv buffer enc
  have lim:=parcel.size.2.2.1
  have pos:=parcel.size.2.1
  have wide : PortRole.bank u.n R+(NN)≤S:=by unfold PortRole.bank;omega
  have posted : Stated z₁ S r (Corner).1 (tip w k) p xs:=by
    rw [pickedEnd,order]
    have eq : q.t=tip w k:=lay.stop
    have v:=registers
    exact ⟨v.left,v.right,v.stem,v.gate,v.tip.trans eq,v.mate,v.source⟩
  have sources : Sources t u R S r (Corner).1 p xs w k f past z₁ d ds routes:=
    ⟨hub.space,hub.arena,live.live.factors.dim,hub.dir,hub.tags,hub.ticket,
      hub.home,hub.reg.base,hub.floor,hub.locked.content,posted,wide,mk,fit.first,fit.last,
      fun i j m=>(fit.all i j m).2,fit.short⟩
  have cc:=circuit h mk pay same cal e app top hub.space.even paired bound hub.floor
  obtain ⟨y,d₁,ds₁,run,receipt⟩:=handed h mk pay same cal lay arm key pack e app top hub.space.even
    paired bound hist sources data sides hub.roles live hub.stored hub.reg hub.locked hub.cached hub.prices
  let budget:=seats (NN) w k (readAt z₁ (NN) (VV) w k)
  exact ⟨z₁,y,S,d₁,ds₁,budget,go.seq run,receipt,mv,site,rfl,
    List.nodup_range.filter _,fun _ m=>cc.full m⟩

#print axioms arrive

end Arm

end PortOwnerView

