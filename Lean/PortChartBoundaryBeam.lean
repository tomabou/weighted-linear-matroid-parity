import PortChartBoundaryUnwind
import BoardFluxCenterWing
/-! Rays given by a genuine old exterior contact.  No claims about
an old chosen donor are needed: the deleted-tip descent supplies it. -/
namespace PortChart.Exit.Boundary
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ParityShieldRound ParityShieldCarry ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open ParityBridge ParityInsertAug ParityNonzero ParityConnectPivot
  PortChart.Boundary ParityBud
open ParityPivotDual (col)
variable {b : Proposal F (Lex P)} {G : ParityBR.Graph Nat}
  {v n : Nat→Lex P} {A M : Nat→Nat→F} {e r t : Nat}

variable {side : Bool} {o d : Option Nat} {z g : Nat}


open ParityShieldPort (depth)
open PortPivot
variable (a : h.Contact sc u) (pkt : Packet h.board M v)
  (zero : Zero h.board v)
local notation "B" => h.board
local notation "W" => h.ledger
local notation "D₀" => bud h.ledger k
local notation "T₀" => tip h.ledger k
local notation "dep" => depth h.board.zones h.board.p h.board.cs

variable {m : Nat→Nat} {N : Nat→Nat→F}
  (busy : h.Busy u) (p : Folios sc u h.front h.ledger routes)
  (both : Double h.front.desk.shelf h.ledger)
  (prior : Archive u h.front h.ledger routes storage)
  (guarded : Guarded h u routes M N v)
  (mk : k∈h.board.new) (c : Child (reserve h.board) j k)
  (one : Only (h.board.installed h.board.matching) (h.board.X++h.board.C)
    (h.board.Y++h.board.T) m)
local notation "R₀" => reserve h.board
local notation "A₀" => h.restarted u routes

open Flow
variable {xs ys : List Nat} {α β γ : Nat→F}

variable (stable : Stable h.board M v)
  {n m₀ : Nat} {side₀ : Bool} {ξ η : Lex P}
  (quiet : Hushed h N v) (fees : Tight h.board.amount (amt h.board v) N)
local notation "TK" => tip (reserve h.board) k


structure Beam (h : Harvest F P) (side : Bool) (l x : Nat) : Prop where
  slot : l∈h.ledger.cs
  old : x∈originalList h.board side
  inner : h.ledger.sets l x=true
  linked : ∃z,h.ledger.sets l z=false ∧ z≠bud h.ledger l ∧ Touch h.front.desk.shelf.M x z

variable (ray : Beam h side l x)
include a ray
theorem Beam.on : (B).zones l x=true :=
  (oldMask a (Origin.first ray.old) l).trans ray.inner

include pkt
theorem Beam.rhs :
    Rhs (B) v l x (v x) (gates (B) side) (wing (B) side l x) :=
  wingRhs a pkt (Origin.first ray.old).banked

include zero busy p stable in
theorem Beam.nullity :
    QuietSide (B) v l x (v x) (gates (B) side) (wing (B) side l x) (imageOf (B) v M) := by
  have on:=Beam.on a ray
  have m:=(Origin.first ray.old).banked
  have ne:=fun j mj=>neverTip a (k:=j) mj ray.old
  cases side
  · exact rightQuiet a pkt zero stable busy p ray.slot m on ne
  exact leftQuiet a pkt zero stable busy p ray.slot m on ne

include p both prior quiet fees in
theorem Beam.relay (off : (B).zones l y=false) (safe : y≠bud (R₀) l)
    (mi : i∈gates (B) side) (nz : wing (B) side l x i≠0)
    (raw : Raw (B) N i y) (pay : (B).amount x y=v x+amt (B) v y) :
    ∃z,(B).zones l z=true ∧ Untipped h z ∧ Raw (B) N z y := by
  obtain ⟨t,ex,ne,hit⟩:=ray.linked
  exact tipUnwind a pkt p both prior quiet fees ray.slot off safe ray.old mi nz raw pay
    (fun _ ml sub=>shines a ray.slot ml sub ex ne hit)

omit ray pkt in
include busy p mk in
theorem noLeader (e : Child (W) l k) : (TK)≠bud (R₀) l := by
  intro same
  have ml: l∈(R₀).cs:=a.annotation.rosterOrder.mem_iff.mpr e.key
  have kc: k∈(R₀).cs:=a.annotation.rosterOrder.mem_iff.mpr (a.visitedFee mk).1
  have mh : Slice.Mark (R₀) l (TK):=by rw [same];exact Slice.outer
  exact e.ne (Slice.oneMark (a.restart busy p).present.base ml kc mh Slice.innerTip)

omit ray pkt in
include mk p in
theorem leftOutside (d : Child (W) l k) (e : Child (W) n k)
    (on : (B).zones n y=true) : y≠bud (R₀) l := by
  obtain ⟨_,scene⟩:=Slice.scene a.phase.base (a.visitedFee mk).1 p
    ⟨a.cards.shape,a.cards.secure⟩ a.paid a.phase.even a.phase.free
  intro same
  change (W).sets n ((W).copied h.front.desk.vacant y)=true at on
  rw [same,copyBudContact a d.key,childFree scene.vault d _ e] at on
  contradiction

#print axioms Beam.on
#print axioms Beam.rhs
#print axioms Beam.nullity
#print axioms Beam.relay
#print axioms noLeader
#print axioms leftOutside
end PortChart.Exit.Boundary
