import PortChartBoundaryGlide
import PortChartBoundarySpike
import BoardFluxNull
/-! Discharging the exposed sides through the actual gauge sequence.
Off-axis orientation is not fixed by the statement. -/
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


include a pkt zero busy p both prior mk c stable
theorem rayBridgeLead (d₀ : Child (W) l k) (e₀ : Child (W) n k) (ne : l≠n)
    (left : Beam h side l x) (right : Beam h side₀ n y)
    (fee : (B).amount x y=v x+v y)
    (nz : mix (gates (B) side) (gates (B) side₀) (wing (B) side l x)
      (wing (B) side₀ n y) (reflected (B) M)≠0) :
    Slice.Lead (A₀) (R₀) k j := by
  obtain ⟨N,g,q,rate,i,mi,ui,r,mr,vr,raw,_⟩:=
    audible a pkt zero stable busy p mk (.inr d₀) (.inr e₀)
      (Beam.rhs a pkt left) (Beam.rhs a pkt right)
      (Beam.nullity a pkt zero busy p stable left)
      (Beam.nullity a pkt zero busy p stable right) fee nz
  obtain ⟨i₁,r₁,ix,rx,ut,ur,last⟩:=
    fasten a pkt p both prior mk q rate d₀ e₀ ne left right fee mi ui mr vr raw
  exact bridged a pkt mk busy p both prior g c d₀ e₀ ne ix rx ut ur last (tagged rate last)

theorem rayTipLead (d₀ : Child (W) l k) (left : Beam h side l x)
    (fee : (B).amount x (TK)=v x+amt (B) v (TK))
    (nz : mix (gates (B) side) [TK] (wing (B) side l x) (fun _=>1) (reflected (B) M)≠0) :
    Slice.Lead (A₀) (R₀) k j := by
  obtain ⟨N,g,q,rate,i,mi,ui,r,mr,_,raw,_⟩:=
    audible a pkt zero stable busy p mk (.inr d₀) (.inl rfl)
      (Beam.rhs a pkt left) (singleRhs a mk v)
      (Beam.nullity a pkt zero busy p stable left)
      (singleWing a pkt zero stable busy p mk) fee nz
  obtain rfl:=List.mem_singleton.mp mr
  obtain ⟨i₁,ix,ut,last⟩:=Beam.relay a pkt p both prior q rate left (externalTip a mk d₀)
    (noLeader a busy p mk d₀) mi ui raw fee
  exact tipped a pkt mk busy p both prior g c d₀ ix ut last (tagged rate last)

theorem rayCenterLead (d₀ : Child (W) l k) (e₀ : Child (W) n k) (me : n∈(B).new)
    (ne : l≠n) (left : Beam h side l x)
    (fee : (B).amount x (bud (W) n)=v x+amt (B) v (bud (W) n))
    (nz : mix (gates (B) side) [bud (W) n] (wing (B) side l x)
      (fun _=>1) (reflected (B) M)≠0) :
    Slice.Lead (A₀) (R₀) k j := by
  apply Classical.byContradiction
  intro no
  obtain ⟨N,g,q,rate,i,mi,ui,r,mr,_,raw,_⟩:=
    audible a pkt zero stable busy p mk (.inr d₀) (.inl rfl)
      (Beam.rhs a pkt left) (centerRhs a mk e₀ v)
      (Beam.nullity a pkt zero busy p stable left)
      (centerWing a pkt zero stable busy p both prior mk c no me e₀) fee nz
  obtain rfl:=List.mem_singleton.mp mr
  have off := (central a mk e₀ d₀.key).trans (externalTip a mk d₀)
  have safe : bud (W) n ≠ bud (R₀) l := by
    intro same
    have eq : bud (W) n=bud (W) l := by
      have raw : (W).copied h.front.desk.vacant (bud (W) n)=bud (W) n :=
        (W).present (a:=h.front.desk) (a.onShelf (a.newBud me))
      rw [same,copyBudContact a d₀.key] at raw
      exact same.trans raw.symm
    exact ne (Slice.oneMark a.phase.base d₀.key e₀.key
      (x:=bud (W) n) (by rw [eq];exact Slice.outer) Slice.outer)
  obtain ⟨i₁,ix,ut,last⟩:=Beam.relay a pkt p both prior q rate left off safe mi ui raw fee
  exact no (centerBridge a pkt mk busy p both prior g c d₀ e₀ me ne ix ut last (tagged rate last))

#print axioms rayBridgeLead
#print axioms rayTipLead
#print axioms rayCenterLead
end PortChart.Exit.Boundary
