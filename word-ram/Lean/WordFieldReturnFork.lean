import WordFieldReturnPair
import WordAuditPairMixed
import WordAuditPairCascade
import PortChartRoundEvent
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine RebuildBorderShape RebuildRep BoardCalendar ParityBR ParitySenderCuts BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k g r e p t d : Nat} {l : Log F P} {a : Diary} {L : List Nat}
  (h : Station sc u s w) (mk : k∈w.cs) (pay : w.falling s.desk s.mark k = true)
local notation "D" => (bud h.board.w k)
local notation "T" => (tip h.board.w k)
local notation "A" => s.desk.s
local notation "Y" => (s.desk.s.entry D)
local notation "W" => (w.wires s.desk)
variable {key mate : Nat → Nat} {pool : Nat → Roster}
open PortController
variable {δ : ParityPrice.Lex P} [Std.IsLinearOrder P] [OrderedAdd P]
  (even : u.m%2=0) (routes : Nat→List Nat)
local notation "Next" => (w.tick s.desk s.mark δ)
local notation "Q" => (bookTiles L T Y key pool mate)
local notation "R" => (father s.desk D)
local notation "Prior" => (l.before (h.shiftBoard δ) δ)
local notation "Key" => (splitKey u w k)
local notation "Pack" => (splitPool u w k routes)
open RebuildGeometry (slot)

open Reopen.Gauge.Mixed (Folios)
variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  (same : l.desk=s.desk) (free : Free u s.desk s.mark)
  (stock : SleepingStock s w)
  (closed : Closed s.desk.s.g s.desk.shelf.M)
  (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ)
  {xs : Nat→List Nat} (words : WordReserve u s w xs)
  (prior : Folios sc u s w routes) (both : Double s.desk.shelf w)
variable {storage : Nat→Nat→List Nat} (lib : PortChart.Exit.Archive u s w routes storage)
local notation "Notes" => (signedNotes s.desk s.mark (indexWords s w storage))
local notation "List0" => (Diary.I (Notes) D)
local notation "Read" => (doorRead s.desk.shelf (List0) Y)
local notation "Paid" => (forgetKey (Next) k)
set_option maxHeartbeats 4900000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false





open ParityGrowthFork ParityUnits
def opening (h:Station sc u s w) (l:Log F P) (k:Nat) (mk:k∈w.cs)
    (δ:ParityPrice.Lex P) (routes:Nat→List Nat) (storage:Nat→Nat→List Nat) :=
  let B:=h.shiftBoard δ
  let q:=Chronicle.tileRequest u s w routes storage k
  let pool:=splitPool u w k routes
  let r:=father s.desk (bud h.board.w k)
  let g:=s.desk.s.entry (bud h.board.w k)
  let v:=orient B k r g (q.mate q.t) mk
  let xs:=itinerary q B k g r mk
  let z:=((l.before B δ).openArm B k mk δ q pool r v.2 xs).shade (dictionary s w k q pool)
  ∃ a:z.desk.Unsealed sc,Fork a.family r v.2 (conduit r xs)

include h even same free stock closed timed pos prior both lib
include mk pay in
theorem releaseFork (price : w.q k+w.q k=δ+δ):
    h.opening l k mk δ routes storage := by
  have font : Typeface u s.desk :=
    ⟨prior.correspon.labels,prior.correspon.sign,prior.correspon.owner⟩
  have assets : Backed sc u s w routes := fun j m _ _ _=>prior.stored j m
  have words := (lib.main.read h.escrow.toNetwork h.ports).words
  have next := h.advance closed timed pos
  obtain ⟨good,_,clean,cal⟩ :=
    h.paidRefresh same stock.cab stock.vault stock.prior closed timed pos mk pay price
  let address := doorRead s.desk.shelf (List0) Y
  let request := bookTiles (List0) T Y (Key) (Pack) address
  have paid := h.paidStock next stock
  have newPlan : KeyPlan next.refreshed k (Key) (Pack) :=
    next.refreshed.planActual (q:=request) (pool:=(Pack)) (xs:=[]) (p:=0)
      mk pay even routes clean cal paid.cab.top
  have plan := h.originalPlan mk pay next newPlan
  have scope : Carriers h k := by
    intro i mi active ax
    have acts := next.refreshed.carriers (q:=request) (pool:=(Pack)) (xs:=[]) (p:=0)
      mk pay even clean cal paid.cab.top
    rcases acts i mi active ax with flat|⟨j,n⟩
    · exact .inl ⟨flat.small,flat.keys,flat.bare⟩
    exact .inr ⟨j,n.key,n.owned,n.home,n.clear⟩
  have reg := h.registered mk pay even routes assets font free scope
  obtain ⟨v,all⟩ := h.throughSigned mk pay stock.cab words
  have parts := h.structuralParts mk pay v plan all.real all.saved stock.mass
  have faces : Faces request h.board.M (Pack) := by
    apply named (mate:=address) (h.namedByWall mk pay v reg.wall)
    rintro _ ⟨i,mi,off,rfl⟩
    obtain ⟨axis,ai⟩ := v.reach _ mi
    exact (reg.all _ axis ai off).apart
  have lay := plan.group.inside h mk pay next price v parts v.mate

  have rig := (v.clock mk pay next).rigid (key:=(Key)) (pool:=(Pack)) (mate:=address)
  have family := h.postFamily (q:=request) mk pay next reg same price
  have run := cal.priced.thread good lay faces

  have pages:=h.clockFolios even routes stock closed timed pos prior
  obtain ⟨app,tree,_,_,_⟩:=next.refreshed.reheaded mk pay clean cal lay run even routes
    rfl family free rfl good faces reg.wall paid (lay.sequence faces) rig pages both
  exact ⟨app.corner,tree⟩
#print axioms releaseFork
end PortChart.Exit.Station
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {xs routes : Nat→List Nat} {h : Harvest F P} {i j : Nat} {storage : Nat→Nat→List Nat}
variable {z : Frontline F P} {b : Books P} {k t d : Nat} {δ : ParityPrice.Lex P}
open ParityGuard (Closed)
open ParityGuard ParityBud ParitySenderTrack BoardCalendar
open Station (forgetKey)
variable {l : Log F P} {q : Pocket F P} {r : Nat} {c : Cutout}

variable {a : RoundState sc u s w routes storage}


theorem RoundState.Release.openedFork
    (old:RoundState.Release a l δ t d k q)
    (event:RoundState.Trigger a δ) (same:l.desk=s.desk):
    a.mounted.st.opening l k old.mature.1 δ routes storage:=
  a.mounted.st.releaseFork old.mature.1 old.mature.2.1 a.even routes same a.mounted.free
    a.mounted.stock event.closed event.timed event.pos a.folios a.both a.prior old.mature.2.2
#print axioms RoundState.Release.openedFork
end PortChart.Exit

namespace WordAudit.Pairs.Scatter
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortEpoch.Physical.Sparse (bitReal doorBits)
open WordAudit.Foreign.Weave (response)
open WordAudit.Foreign.Notify (entry)
open WordOrbit.Address (axes)
open WordRAM WordRAM.Native WordRAM.Native.Low32
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E : Record}
  {b k d i j l N:Nat} {name:Nat→Nat} {M h:Mem b} {t:WordAudit.Tick F P} {δ:ParityPrice.Lex P}
local notation "Q" => (qtile u x k)

open Reopen (cabin cabin_iff)
open WordRAM.Native.Low32.Chrono.Tint (number)

open WordWide (lit)
open WordRAM.Native.Low32.Ingest (bit dir)
open WordRAM.Native.Low32.Chrono.Tint (Reads load iteE)
open WordAudit.Nest (Tabs Output)
open Build (at8 onChild pickLive Gets)
variable {ρ:Env b} {a' y' z':Mem b} {xs:List Nat} {g p d₀ n q:Nat} {e e₁:Expr} {v:Int}
variable {w:Books P} {js:List Nat} {rot:Bool}

open Chrono.Tint
variable {A:List Nat} {B:Bool} {S:Frontline F P} {L:List Nat}

open WordOrbit.Stamp (domain active)
open BoardCalendar BoardWalk
variable {s:Log F P} {pool cells:Nat→Roster} {xs₀:Legs} {y₀ r₀ g₀ p₀:Nat}

def claim (u:Input F P) (x:Sheet F P) (k g:Nat) (L:List Nat) (i:Nat):Nat:=
  if i∈L then
    if x.book.sets k i then g+(qtile u x k).key i+1 else number x.pre.line.desk i
  else 0

def remain (u:Input F P) (x:Sheet F P) (k:Nat):List Nat:=
  domain u x.book (x.book.cs.erase k)

theorem away (r:Realized sc u x k t) (mi:i∈remain u x k):
    i∈x.pre.line.desk.shelf.axes ∧ i≠x.book.tip k ∧ i≠x.book.stalk k:=by
  obtain ⟨p,a,d⟩:=(active r.pre r.sites.mem _).mp mi
  refine ⟨p,?_,?_⟩
  · unfold Books.tip;split <;>assumption
  unfold Books.stalk;split <;>assumption

theorem agreement (r:Realized sc u x k t) (same:s.desk=x.pre.line.desk)
    (pay:Break (s.before (r.pre.state.mounted.st.shiftBoard δ) δ)
      (r.pre.state.mounted.st.shiftBoard δ) k r₀ g₀ r.sites.mem sc δ):
    let B:=r.pre.state.mounted.st.shiftBoard δ
    let log:=(s.before B δ).openArm B k r.sites.mem δ Q pool r₀ p₀ xs₀
    let Z:=log.shade cells
    Z.desk.shelf.axes.Perm (remain u x k) ∧
    claim u x k s.offset (remain u x k)=number Z.desk:=by
  intro B log Z
  have eq:Z.desk.shelf.axes.Perm (remain u x k):=
    Thread.axes (xs:=xs₀) (q:=Q) (pool:=pool) (p:=p₀) pay
  refine ⟨eq,?_⟩
  funext i
  rw [claim];conv => rhs;rw [number]
  by_cases mi:i∈remain u x k
  · rw [ite_eq_left mi,ite_eq_left (eq.mem_iff.mpr mi)]
    obtain ⟨m,_,ne⟩:=away r mi
    have law:Z.desk.s.g.block i=
        if s.desk.s.g.block i=s.desk.s.g.block (x.book.stalk k) then
          s.offset+(Q).key i else s.desk.s.g.block i:=
      Thread.status (s:=s.before B δ) (b:=B) (m:=r.sites.mem) (xs:=xs₀) (q:=Q) (pool:=pool)
        (r:=r₀) (p:=p₀) (δ:=δ)
    have key:x.book.sets k i=true ↔ x.pre.line.desk.s.g.block i=x.pre.line.desk.s.g.block (x.book.stalk k) :=by
      have a:=r.pre.state.mounted.st.tagAll r.sites.mem r.sites.pay m
      exact ⟨fun v=>(a.mp v).1,fun e=>a.mpr ⟨e,ne⟩⟩
    rw [law,same,number,ite_eq_left m]
    by_cases on:x.book.sets k i=true
    · rw [ite_eq_left on,ite_eq_left (key.mp on)]
    rw [ite_eq_right on,ite_eq_right (fun e=>on (key.mpr e))]
  rw [ite_eq_right mi,ite_eq_right (fun e=>mi (eq.mem_iff.mp e))]

#print axioms agreement
end WordAudit.Pairs.Scatter
