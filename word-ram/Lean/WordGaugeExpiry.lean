import WordGaugeSlope
/-! A hot release does *not* require a second unrelated invoice. All
conduit keys lie in the fresh offset interval, whereas preserved blocks
have old names. Old active slopes survive throughout, except in the
retired block (and a conservative single allowance for the latch head). -/
namespace WordOrbit.Raw
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBud
  ForestLine.Executable PortChart.Exit BoardCalendar BoardWalk
open RebuildMove (bud)
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k g r e p t d : Nat} {l : Log F P}
  (h : Station sc u s w) (mk : k∈w.cs) (pay : w.falling s.desk s.mark k = true)
local notation "D" => (bud h.board.w k)
local notation "A" => s.desk.s
variable {pool : Nat → Roster} {δ : Lex P} {q : Tiles} {G : ParityBR.Graph Nat} {xs : Legs}
  (same : (l.tick δ).desk=s.desk)
  (u0 : Calibration l h.board k r g mk sc δ) (lay : Inside q G h.board k g)
  (run : Thread (l.before h.board δ) h.board k g r mk sc δ q pool e p xs)
local notation "Z" => (l.openArm h.board k mk δ q pool r p xs)
local notation "B" => (s.desk.s.g.block D)
local notation "K" => (Station.dictionary s w k q pool)
local notation "X" => (Desk.dim (Log.desk Z) K)
local notation "Tag" => (Station.remarks l D s.mark q pool (Station.occupied w k q.key))






include h mk same u0 lay run
variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
theorem doneLocal {kids:List Nat}
    (names : Log.mustFold (Z).desk p r=true→l.FreePair t d) :
    Local s (Settlement.done ((Z).shade (K)) Tag (K) (Station.forgetKey w k)
      kids xs r p t d).front 2 := by
  let v : Frontline F P := ⟨X,Tag,K⟩
  refine ⟨[B,(X).s.tipKey (conduit r xs)],Nat.le_refl _,?_⟩
  intro i mi active off
  have away : s.desk.s.g.block i≠B := fun e=>off (List.mem_cons.mpr (.inl e))
  have tip : s.desk.s.g.block i≠(X).s.tipKey (conduit r xs) :=
    fun e=>off (List.mem_cons.mpr (.inr (List.mem_singleton.mpr e)))
  obtain ⟨live,b,role₀,_,_,_,mark⟩:=h.preserved mk same u0 lay run mi away
  have eq : raw v i=raw s i := by
    apply sameRaw
    · have ne : (Z).desk.s.g.role i≠.idle := fun z=>role active (role₀.symm.trans z)
      exact (Desk.dimVisible (.inl ne)).trans role₀
    change (Tag) ((Z).desk.s.g.block i)=_
    rw [b,mark]
  unfold Settlement.done
  dsimp only
  split
  next hot =>
    have pair := Thread.free (q:=q) (pool:=pool) (p:=p) (xs:=xs) (t:=t) (d:=d)
      u0.priced (names hot)
    rw [Log.tintOpen (b:=h.board) (m:=mk)] at pair
    have fr : v.desk.shelf.Fresh (v.desk.tag (conduit r xs) t d) :=
      ⟨pair.1,pair.2.1,pair.2.2.1⟩
    have out : (Z).desk.s.g.block i ∉ (conduit r xs).keys (Z).desk.s.g.block := by
      intro listed
      simp only [conduit,Cutout.keys,↓reduceIte,List.nil_append] at listed
      obtain ⟨y,my,eq₁⟩ := List.mem_map.mp listed
      obtain ⟨⟨x,y⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp my)
      have valid := (run.route.member hm).swap
      have area := lay.reach _ (Tiles.listed.mp (lay.layout.pairFacts valid.1).1).1
      have internal : l.desk.s.g.block y=l.desk.s.g.block D := u0.neg.block _ area.1 area.2
      change (Z).desk.s.g.block y=(Z).desk.s.g.block i at eq₁
      rw [←same] at mi away
      change l.desk.s.g.block i ≠ l.desk.s.g.block D at away
      rw [Thread.status (b:=h.board) (m:=mk),Thread.status (b:=h.board) (m:=mk),
        ite_eq_left internal,ite_eq_right away] at eq₁
      exact l.smallerBlock (q.key y) mi eq₁.symm
    have kept := latchAt fr live out (fun e=>tip (b.symm.trans e))
    exact ⟨kept.1,kept.2.trans eq⟩
  exact ⟨live,eq⟩

#print axioms doneLocal
end WordOrbit.Raw

open WordOrbit.Raw
set_option maxRecDepth 8500
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine RebuildBorderShape RebuildRep BoardCalendar ParityBR ParitySenderCuts BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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
variable {δ : Lex P} [Std.IsLinearOrder P] [OrderedAdd P]
  (even : u.m%2=0) (routes : Nat→List Nat)
local notation "Next" => (w.tick s.desk s.mark δ)
local notation "Q" => (bookTiles L T Y key pool mate)
local notation "R" => (father s.desk D)
local notation "Prior" => (l.before (h.shiftBoard δ) δ)
local notation "Key" => (splitKey u w k)
local notation "Pack" => (splitPool u w k routes)
open RebuildGeometry (slot)

variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  (same : l.desk=s.desk) (free : Free u s.desk s.mark)
  (stock : SleepingStock s w)
  (closed : Closed s.desk.s.g s.desk.shelf.M)
  (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ)
  (font : Typeface u s.desk) (assets : Backed sc u s w routes)
  {xs : Nat→List Nat} (words : WordReserve u s w xs)
include h even same free stock closed timed pos font assets words

local notation "Notes" => (signedNotes s.desk s.mark xs)
local notation "List0" => (Diary.I (Notes) D)
include mk pay in
set_option maxHeartbeats 2400000 in
theorem cashLocal
    (price : w.q k+w.q k=δ+δ)
    (names : (h.cash l k mk δ (List0) routes
      (doorRead s.desk.shelf (List0) Y) t d).spent=true→l.FreePair t d) :
    let result := h.cash l k mk δ (List0) routes (doorRead s.desk.shelf (List0) Y) t d
    WordOrbit.Raw.Local s result.front 2 := by
  have next := h.advance closed timed pos
  obtain ⟨good,adjust,clean,cal⟩ :=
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
  have run := cal.priced.thread good lay faces
  rw [h.cashSpent] at names
  dsimp only
  unfold cash
  simp only [Log.present (s:=l) (b:=h.shiftBoard δ) (k:=k) (m:=mk) (δ:=δ)]
  exact doneLocal
    (kids:=l.remaining (h.shiftBoard δ) k mk request
      (itinerary request (h.shiftBoard δ) k Y R mk))
    next.refreshed mk clean cal lay run names

#print axioms cashLocal
end PortChart.Exit.Station

namespace WordOrbit.Raw
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open ParityGuard (Role move)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
variable {s v : Frontline F P} {w : Books P} {i j k d t : Nat} {δ : Lex P} {c : Cutout}

open PortChart.Exit.Station BoardCalendar
theorem expiry {l : Log F P} {q : Pocket F P} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
    {a : RoundState sc u s w routes storage} (old : a.Release l δ t d k q)
    (event : a.Trigger δ) (same : l.desk=s.desk) (names : q.result.spent=true→l.FreePair t d) :
    Local s q.result.front 2 := by
  have st := a.mounted.st
  have take := old.paidOut
  simp only [Station.disburse,old.selected,dite_eq_left old.mature.1,Option.some.injEq] at take
  rw [←take] at names ⊢
  have font : Typeface u s.desk :=
    ⟨a.folios.correspon.labels,a.folios.correspon.sign,a.folios.correspon.owner⟩
  have assets : Backed sc u s w routes := fun j m _ _ _ => a.folios.stored j m
  have words := (a.prior.main.read st.escrow.toNetwork st.ports).words
  exact st.cashLocal (t:=t) (d:=d) old.mature.1 old.mature.2.1 a.even routes same
    a.mounted.free a.mounted.stock event.closed event.timed event.pos font assets words old.mature.2.2 names

#print axioms expiry
end WordOrbit.Raw

