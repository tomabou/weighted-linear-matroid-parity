import PortChartGaugeOccupancy

/-! The complete gauge rule reduces to the signed-node labels alone. Neither a donor, a port, nor a newly valid incidence list is supplied as data. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

namespace Heritage
open ForestLine.Executable (Proposal)
open ParityPeelPass (Gate hull Secure Before fix legal same local_change)
open ParityPeelMixed (Away current)
open ParityBR (Graph)
variable {Q : Type} [IntModule Q] [LE Q] [LT Q] {d : Proposal F Q}
  {G : Graph Nat} {A M N : Nat→Nat→F} {rs X Y R C : List Nat}
  {p q : Gate Nat} {ps qs : List (Gate Nat)}

def SignedNode (sc : Scalars P) (u : Input F P) (B : List Nat) (w : Books P)
    (routes : MapBook) (k : Nat) :=
  ∃ n : ForestChain.Node Nat (List.range (grand u)) (place w k),
    (∀ i,n.live i ↔ i∈routes k) ∧ n.Normal (ForestLine.coeff B) ∧
    n.Price sc (H w) (start w k)

def NewWords [DecidableEq P] (sc : Scalars P) (u : Input F P) (h : Harvest F P)
    (routes : MapBook) :=
  ∀ (g : Tray F) (k : Nat) (ks : List Nat) (r : Nat),
    k∈h.board.new →
    Reached (reserve h.board) (selector h) (rack h.board) g (k::ks) →
    Vault sc u g (reserve h.board) →
    selector h g k=some r →
    Pivot g (reserve h.board) k r →
    (∀j,Child (reserve h.board) j k→Settled sc u g (reserve h.board) (nextRoutes h routes) j) →
    (∀i,i∈nextRoutes h routes k ↔ Eligible g (reserve h.board) (nextRoutes h routes) k r i) →
    SignedNode sc u h.board.B' (reserve h.board) (nextRoutes h routes) k

variable [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P]
    [Std.LawfulOrderLT P] {h : Harvest F P} (ok : h.Sound sc u s w)

variable (busy : h.Busy u) {ks : List Nat}
include ok busy

theorem inZone (mk : k∈h.board.new) :
    ∃i,i∈ends (graph u) ∧ (reserve h.board).sets k i=true := by
  obtain ⟨i,mi⟩ := List.exists_mem_of_ne_nil _ (ok.occupied busy mk)
  obtain ⟨selected,active⟩ := List.mem_filter.mp mi
  exact ⟨i,(ok.selectedReal.mp selected).1,
    (maskAxis h.board k (Spine.realAxis ok selected)).trans active⟩

theorem newRule (words : NewWords sc u h routes) (mk : k∈h.board.new)
    (reach : Reached (reserve h.board) (selector h) (rack h.board) g (k::ks))
    (v : Vault sc u g (reserve h.board))
    (children : ∀j,Child (reserve h.board) j k→
      Settled sc u g (reserve h.board) (nextRoutes h routes) j) :
    Settled sc u (visit (reserve h.board) (selector h) g k)
      (reserve h.board) (nextRoutes h routes) k := by
  obtain ⟨r,choice,p₁,edit⟩ := touches ok busy mk reach
  have spec := generated ok routes reach choice
  have node := words g k ks r mk reach v choice p₁ children spec
  rw [edit]
  refine ⟨⟨fun i m=>((spec i).mp m).2.1,occupied v p₁.key children (inZone ok busy mk) spec,?_⟩,
    covered v p₁ children spec⟩
  have same : g.B=h.board.B' := by
    obtain ⟨xs,_,rfl⟩ := reach
    exact (tour ok.vault (selector h) xs).realB
  rw [(done v p₁).1.realB,same]
  exact node

theorem rule (old : ∀k∈h.ledger.cs,Settled sc u h.front.desk.shelf h.ledger routes k)
    (words : NewWords sc u h routes) :
    Rule sc u (reserve h.board) (selector h) (rack h.board)
      (Fitted sc u (reserve h.board) (nextRoutes h routes)) := by
  intro g k ks reach v m children
  change k∈(h.board.old++h.board.new).reverse at m
  rcases List.mem_append.mp (List.mem_reverse.mp m) with mk|mk
  · exact ready ok mk (old _ (label ok mk)) (oldRoutes ok routes mk) reach
  exact newRule ok busy words mk reach v (fun j c=>children j c.key c.ne c.below)

#print axioms inZone
#print axioms newRule
#print axioms rule
end Heritage
end Gauge
end Reopen
end Exit
end PortChart

