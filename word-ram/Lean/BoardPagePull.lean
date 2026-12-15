import BoardPageRehead
/-! The concrete BR4 file is admissible immediately after the
selected predecessor is routed. Both the released and the newly folded
records are read from the deterministic execution, not from a witness. -/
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


include h even same free stock closed timed pos prior both lib

local notation "V" => (h.withPages l k mk δ (List0) routes (Read) t d)
include mk pay in
theorem readyArchive
    (price : w.q k+w.q k=δ+δ)
    (names : (V).result.spent=true→l.FreePair t d) :
    (V).Loaded u (h.withVolumes l k mk δ (List0) routes (Read) t storage) := by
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
  change (h.cash l k mk δ (List0) routes (Read) t d).spent=true→l.FreePair t d at names
  rw [h.cashSpent] at names
  have pages := h.clockFolios even routes stock closed timed pos prior
  have filed : PortChart.Exit.Archive u next.freshen (Next) routes storage :=
    ⟨h.clockLibrary routes closed timed pos lib.main,
     (lib.clock h δ).covered rfl (fun _ _ _ _ _ _ _=>rfl)⟩
  unfold withPages withVolumes
  simp only [Log.present (s:=l) (b:=h.shiftBoard δ) (k:=k) (m:=mk) (δ:=δ)]
  exact next.refreshed.putArchive mk pay clean cal lay run even routes rfl family
    free rfl good faces reg.wall paid (lay.sequence faces) rig pages both filed names



theorem pullArchive
    (paid : w.cap s.desk s.mark = some (δ+δ))
    (names : ∀ v,h.disburse l (Notes) routes δ t d=some v → v.spent=true→l.FreePair t d) :
    ∃ k ∈ w.cs, w.winner s.desk s.mark=some k ∧ w.falling s.desk s.mark k=true ∧
      (Next).q k=0 ∧
      ∃ v,h.pull l (Notes) routes δ t d=some v ∧
        h.disburse l (Notes) routes δ t d=some v.result ∧ v.result.Sound sc u l δ ∧
        v.Split sc u (forgetKey (Next) k) routes t d ∧ v.Indexed sc u (forgetKey (Next) k) routes ∧
        v.Loaded u (h.refill l routes δ t storage) := by
  obtain ⟨k,selected,m,pay,price⟩ := Books.capRead paid
  refine ⟨k,m,selected,pay,Books.zeroAt h.escrow.toNetwork m pay price,?_⟩
  simp only [pull,disburse,refill,selected,dite_eq_left m] at names ⊢
  refine ⟨_,rfl,rfl,?_⟩
  have words := (lib.main.read h.escrow.toNetwork h.ports).words
  have receipt := h.withPagesSplit m pay even routes same free stock closed timed pos
    words prior both price (names _ rfl)
  exact ⟨receipt.1,receipt.2,receipt.2.indexed even,
    h.readyArchive m pay even routes same free stock closed timed pos prior both lib
      price (names _ rfl)⟩

#print axioms readyArchive
#print axioms pullArchive
end PortChart.Exit.Station
