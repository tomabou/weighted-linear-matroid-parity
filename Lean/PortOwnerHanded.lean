import PortOwnerSupporting

set_option linter.deprecated false
/-! Pre-latch output: physical roles, header images, immutable hooks, fuel stock and controlled predecessor closure. -/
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

open PortGauge.Trim.Yard.Files (Home priceAt zeroCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortRefresh (Plan Prices)
open PortScanArena (mark)
open PortSeat (Locked)
open PortFreshBank (Stored)
open PortArm.Donor (Tagged)
open PortClip (Live)
variable {rr : PortRoster.Roster} {stock : List Nat} {st : FiveStore.Store F}

structure Handed (t : Table) (u : Input F P) (R S r γ p k : Nat) (xs : Legs)
    (stock : List Nat) (rr : PortRoster.Roster) (st : FiveStore.Store F)
    (x y : Ctrl F P) (w : Books P) (f past : Nat→Nat) (routes : Nat→List Nat)
    (a d : Desk F P) (ms ds : Nat→Option Nat) : Prop where
  frame : Page.Frame u.n R x y
  plan : Plan t u R y rr d
  tagged : Tagged (mark u.n R) (physical u.n) y ds
  view : AwakeView a d ms ds
  buffer : Live t u st y
  stored : Stored t u y stock
  reg : Registry y (physical u.n) R (vault u.n R) w.cs.length
  data : Home y u.n R (vault u.n R) w f past
  ticket : y.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k
  post : Stated y S r γ (tip w k) p xs
  locked : Locked y u.n R (forgetKey w k) routes
  cached : Cached y (physical u.n) R (vault u.n R) (forgetKey w k)
  safe : ∀i j,d.s.g.role i=.plus → d.s.prev (d.s.g.block i)=some j →
     j∈d.shelf.axes ∧ j≠bud w k ∧ j≠tip w k

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
include h mk pay same cal lay arm key pack
theorem handed (e : AwakeView s.desk d s.mark ds)
    (app : Turnstile sc u (A) (W)) (top : Topology w)
    (even : u.m%2=0) (paired : Paired w)
    (bound : ∀i∈s.desk.shelf.axes,i<physical u.n) (hist : Backed sc u s w routes)
    (sources : Sources t u R S r γ p xs w k f past x d ds routes)
    (encoded : PortRoster.Encoded t u rr x)
    (sides : PortRoster.Shows (physical u.n) rr false (Y).shelf.rows (Y).shelf.cols)
    (roles : PortRole.Words u.n R x d)
    (buffer : Live t u st x) (fuel : Stored t u x stock)
    (reg : Registry x (physical u.n) R (vault u.n R) w.cs.length)
    (ledger : Locked x u.n R w routes)
    (cache : Cached x (physical u.n) R (vault u.n R) (W))
    (fee : Prices t u x d) :
    ∃y d₁ ds₁,Runs sc u (Page.command t) x y (Page.bill u.n (Task).ids.length) ∧
       Handed t u R S r γ p k xs stock rr st x y w f past routes (Y) d₁ (T) ds₁:=by
  have cc:=circuit h mk pay same cal e app top even paired bound sources.floor
  obtain ⟨y,d₁,ds₁,go,done,v₀,dir,tags,hue,safe⟩:=
    issued h mk pay same cal lay arm key pack e app top even paired bound hist sources encoded sides roles
  have fr:=done.frame
  have n:=sources.limit.1
  have ar:=sources.arena
  have hn : 0<u.n:=by unfold physical at n;omega
  have budBound j (mj:j∈w.cs) := bound _ (cc.before.budAxis mj)
  have linkBound (j : Nat) (mj:j∈(W).cs) : ((W).link j).1<physical u.n :=
    bound _ (List.mem_append_left _ (List.mem_append_right _
      (cc.before.endsOf (List.mem_of_mem_erase mj)).1))
  have plan : Plan t u R y rr d₁:=by
    refine ⟨fr.arena ar,fr.space ar sources.space,(fr.dim ar).trans sources.size,
      dir,fr.encoded ar encoded,?_,?_,?_,hue,?_⟩
    · rw [v₀.shelf];exact sides
    · rw [v₀.shelf];exact app.corner.sparse.1
    · intro i mi
      rw [v₀.shelf] at mi
      exact bound _ (cc.subset mi)
    intro i mi
    rw [v₀.shelf] at mi
    have md : i∈d.shelf.axes:=by rw [e.shelf];exact cc.subset mi
    rw [v₀.height,feesSame (q:=q) (p:=p) (xs:=xs) (pool:=pool) (r:=r) h mk same,←e.height]
    unfold PortDeadlineMerge.key
    rw [fr.val]
    exact fee i md
  exact ⟨y,d₁,ds₁,go,fr,plan,tags,v₀,fr.live ar buffer,fr.stored ar fuel,
    fr.reg reg n,fr.banks hn sources.data,fr.pointer sources.ticket n,fr.arm sources.high sources.post n,
    Page.eraseLocked (fr.locked hn ledger budBound),fr.cache hn cache linkBound,safe⟩

#print axioms handed

end Arm

end PortOwnerView

