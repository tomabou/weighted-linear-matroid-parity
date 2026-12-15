import BoardGaugeCases
/-!
Node signatures need only be compared on actual ground identifiers.
Ownership on stale dummy addresses is never consulted.
-/
namespace ForestChain
variable {X : Type} {ls : List Nat} {A B : Nat→Prop} {sig f : Nat→Int}

theorem Good.crop (a : Good ls sig A f) (sub : ∀j∈ls,A j→B j) : Good ls sig B f :=
  ⟨a.live,fun i nz=>⟨sub _ (a.used i nz).2.1 (a.used i nz).1,(a.used i nz).2⟩,a.small⟩

def Node.crop (n : Node X ls A) (sub : ∀j∈ls,A j→B j) : Node X ls B :=
  ⟨n.live,n.tag,fun x live=>(n.good x live).crop sub,n.sep⟩

end ForestChain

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

structure Typeface (u : Input F P) (a : Desk F P) : Prop where
  list : a.s.ls=List.range (grand u)
  sign : a.s.sign=coeff a.shelf.B
  owner : ∀ j∈List.range (grand u),a.s.owner j=a.s.g.block (2*j)

def Backed (sc : Scalars P) (u : Input F P) (s : Frontline F P)
    (w : Books P) (routes : Nat→List Nat) :=
  ∀ j∈w.cs,∀ d,s.mark (s.desk.s.g.block (w.link j).1)=some d →
    s.desk.s.g.role d≠.minus → Settled sc u s.desk.shelf w routes j

include h mk in
theorem lonePayment (on : w.sets k i=true) (off : ∀j∈w.cs.erase k,w.sets j i=false) :
    depth w.sets w.q w.cs i=w.q k := by
  suffices ∀ L, L⊆w.cs → L.Nodup →
      depth w.sets w.q L i=if k∈L then w.q k else 0 by
    rw [this _ (fun _ m=>m) h.escrow.unique,ite_eq_left mk]
  intro L
  induction L with
  | nil => simp [depth]
  | cons j L ih =>
    intro sub nd
    obtain ⟨miss,ns⟩ := List.nodup_cons.mp nd
    rw [depth,ih (fun _ m=>sub (List.mem_cons_of_mem _ m)) ns]
    by_cases e : j=k
    · subst j
      simp only [on,ite_true,ite_eq_right miss,List.mem_cons_self,AddCommMonoid.add_zero]
    have absent := off _ (h.escrow.unique.mem_erase_iff.mpr ⟨e,sub List.mem_cons_self⟩)
    simp [absent,List.mem_cons,Ne.symm e,AddCommMonoid.zero_add]

include h mk pay
variable (settled : Backed sc u s w routes) (dir : HeadCase u w k i j)
include settled dir in
theorem keeps : Settled sc u s.desk.shelf w routes j := by
  have old := List.mem_of_mem_erase dir.key
  have pos : w.sets k (w.stalk j)=true := (dir.home _ (Reopen.cabin_iff.mpr (.inr rfl))).1
  have label := h.flag mk pay
  have address := ((h.tagAll mk pay (h.escrow.stalk old).1).mp pos).1
  exact settled _ old D ((congrArg s.mark ((h.escrow.stalk old).2.1.symm.trans address)).trans
    label.1) (by rw [label.2];decide)

omit pay in
include dir in
theorem correction : ancestorPay w j=w.q k :=
  h.lonePayment mk (dir.home (w.stalk j) (Reopen.cabin_iff.mpr (.inr rfl))).1 dir.clear

#print axioms lonePayment
#print axioms keeps
#print axioms correction
end PortChart.Exit.Station
