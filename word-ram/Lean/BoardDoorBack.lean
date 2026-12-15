import BoardGaugeBare
import PortWordReserve
/-!
Only the one signed ward at the selected entrance is used. This
does not need forward direction or positivity on unrelated cuts.
-/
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
variable {δ : Lex P} 
  (even : u.m%2=0) (routes : Nat→List Nat)
local notation "Next" => (w.tick s.desk s.mark δ)
local notation "Q" => (bookTiles L T Y key pool mate)
local notation "R" => (father s.desk D)
local notation "Prior" => (l.before (h.shiftBoard δ) δ)
local notation "Key" => (splitKey u w k)
local notation "Pack" => (splitPool u w k routes)
open RebuildGeometry (slot)

open Reopen.Gauge (Settled ancestorPay start place exposed)
open Reopen (H cabin headKey)
open ParityShieldPort (depth)
open ForestChain
open ForestLine (coeff)
variable {z x : Nat}

variable (settled : Backed sc u s w routes) (font : Typeface u s.desk)
  (free : Free u s.desk s.mark)
include h mk pay

include even settled font free in
theorem registered (scope : Carriers h k) : Registered h k (Key) (Pack) := by
  constructor
  · intro i mi on nt x hit sep
    rcases scope i mi on nt with flat|⟨j,dir⟩
    · exact plainWall routes flat
    exact h.nestedWall mk pay routes settled dir hit sep
  intro i mi on nt
  rcases scope i mi on nt with flat|⟨j,dir⟩
  · exact h.plainNode mk pay even routes font free flat on
  exact h.nestedNode mk pay routes settled font dir

theorem throughWard (cab : Cabinet s w) (word : Ward u s.desk w Y D L) :
    Door h k L ∧ Bundle u w (L++[D]) := by
  have v := h.armed.ready.live
  have send := (h.flag mk pay).2
  have prior := (h.returning mk pay).1
  have level := (v.book.entrance send prior).2
  obtain ⟨outer,inside⟩ := List.nodup_cons.mp word.nd
  have cross : (D::L).Perm (L++[D]) := by
    change ([D]++L).Perm _
    exact List.perm_append_comm
  have meet : Bundle u w (L++[D]) :=
    ⟨fun e m=>by rw [←cross.mem_iff,←cross.mem_iff];exact word.whole.real e m,
      word.whole.saved.perm cross⟩
  have both : (D∈L++[D] ↔ T∈L++[D]) := by
    have pair := (meet.saved k mk).1
    change (w.stalk k∈L++[D] ↔ w.tip k∈L++[D])
    unfold Books.stalk Books.tip
    split
    · exact pair.symm
    exact pair
  have dis : T ≠ D := by
    intro eq
    have blank := (h.escrow.marks _ _ (h.flag mk pay).1).2.2 _ mk
    have tip0 : w.sets k T=true := (h.escrow.tipData mk).2
    exact Bool.false_ne_true (blank.symm.trans (eq ▸ tip0))
  have term : T∈L := (List.mem_append.mp
    (both.mp (List.mem_append_right _ (List.mem_singleton_self _)))).resolve_right
      (fun x=>dis (List.mem_singleton.mp x))
  have apart : Y ≠ T := by
    intro eq
    have hit : Touch s.desk.shelf.M (father s.desk D) Y := v.links _ _ send prior
    rw [eq] at hit
    have same := cab.kept.enclosed h.escrow.toNetwork v.sparse mk _ hit.symm
    have place : (A).g.block T = (A).g.block D := ((h.tagAll mk pay
      (h.escrow.toNetwork.tipData mk).1).mp (h.escrow.toNetwork.tipData mk).2).1
    exact Nat.ne_of_lt (v.book.parent _ _ send prior).2.1
      (congrArg (A).depth (same.symm.trans place))
  refine ⟨⟨inside,word.here,term,apart,?_,word.only,?_⟩,meet⟩
  · intro i mi
    have axis := word.axis mi
    exact ⟨h.rowOrder.mem_iff.mp axis,(h.tagAll mk pay axis).mpr
      ⟨(word.group i mi).trans level,fun eq=>outer (eq ▸ mi)⟩⟩
  intro z mz pos
  exact word.traces h.escrow.toNetwork h.armed.ready.table
    ((congrArg s.mark level).trans (h.flag mk pay).1) _ ⟨z,mz,pos,rfl⟩

theorem throughSigned {xs : Nat→List Nat} (cab : Cabinet s w) (signed : WordReserve u s w xs) :
    Door h k ((signedNotes s.desk s.mark xs).I D) ∧
      Bundle u w ((signedNotes s.desk s.mark xs).I D++[D]) := by
  have tag := h.flag mk pay
  rw [(signedNotes.reversed tag.1 xs).1]
  exact h.throughWard mk pay cab (signed.backward h tag.2 (h.returning mk pay).1 tag.1)

#print axioms registered
#print axioms throughWard
#print axioms throughSigned
end PortChart.Exit.Station
