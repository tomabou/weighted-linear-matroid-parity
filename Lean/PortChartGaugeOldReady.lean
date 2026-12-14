import PortChartGaugeOldPrice
import PortChartOccupied

/-! Inherited dictionaries cover every old key after the actual sweep. Old keys form the initial, inactive segment of the deterministic order; only touched keys can issue a projection. -/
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

def selector [DecidableEq P] (h : Harvest F P) : Pick F :=
  Spine.first (reserve h.board) h.board.new

omit [LE P] [DecidableLE P] in
theorem skips [DecidableEq P] (g : Tray F) (w : Books P)
    (off : ∀j∈X,j∉Y) : traverse w (Spine.first w Y) g X=g := by
  induction X with
  | nil => rfl
  | cons j xs ih =>
    change traverse w (Spine.first w Y) (visit w (Spine.first w Y) g j) xs=_
    have z : visit w (Spine.first w Y) g j=g := Spine.untouched (off _ List.mem_cons_self)
    rw [z]
    exact ih (fun _ m=>off _ (List.mem_cons_of_mem _ m))

variable [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P]
    [Std.LawfulOrderLT P] {h : Harvest F P} (ok : h.Sound sc u s w)

variable {ks : List Nat} {next : Nat→List Nat}
    (mk : k∈h.board.old)
    (old : Settled sc u h.front.desk.shelf h.ledger routes k)
    (keep : next k=routes k)
include ok mk

include old keep in
theorem inherited : Settled sc u (rack h.board) (reserve h.board) next k := by
  have into (j : Nat) (m : place h.ledger k j) : place (reserve h.board) k j := by
    rw [place,sameMask ok mk]
    exact m
  obtain ⟨node,live,normal,prices⟩ := old.1.node
  refine ⟨⟨?_,?_,node.region into,?_,?_,?_⟩,?_⟩
  · rw [keep,sameMask ok mk]
    exact old.1.inner
  · rw [keep]
    exact old.1.occupied
  · rw [keep]
    exact live
  · intro i mi
    have a := normal i mi
    refine ⟨a.live,?_,a.small⟩
    intro j ne
    obtain ⟨where₀,hit,eq⟩ := a.used j ne
    exact ⟨into j where₀,hit,eq.trans (sign ok mk where₀).symm⟩
  · exact node.regionPrice into prices
      (fun _ m=>stableH ok mk (old.1.inner _ ((live _).mp m))) (fixedStart ok mk)
  intro i mi hit
  have key := exposedBefore ok mk mi hit
  rw [keep]
  rw [sameMask ok mk] at mi
  exact old.2 i mi key

theorem notNew : k∉h.board.new :=
  fun n=>(List.nodup_append.mp (ok.annotation.all.nodup_iff.mpr ok.annotation.ids)).2.2 _ mk _ n rfl

theorem untouched (reach : Reached (reserve h.board) (selector h) (rack h.board) g (k::ks)) :
    g=rack h.board ∧ visit (reserve h.board) (selector h) g k=rack h.board := by
  obtain ⟨pre,order,rfl⟩ := reach
  change (h.board.old++h.board.new).reverse.reverse=pre++k::ks at order
  rw [List.reverse_reverse] at order
  have part : pre⊆h.board.old := by
    rcases List.append_eq_append_iff.mp order with ⟨xs,_,e⟩|⟨xs,e,_⟩
    · exact False.elim (notNew ok mk (e ▸ List.mem_append_right _ List.mem_cons_self))
    rw [e]
    exact fun _ m=>List.mem_append_left _ m
  have sub : ∀j∈pre,j∉h.board.new := fun _ m=>notNew ok (part m)
  have z : traverse (reserve h.board) (selector h) (rack h.board) pre=rack h.board := skips _ _ sub
  rw [z]
  exact ⟨rfl,Spine.untouched (notNew ok mk)⟩

include old keep in
theorem ready (reach : Reached (reserve h.board) (selector h) (rack h.board) g (k::ks)) :
    Settled sc u (visit (reserve h.board) (selector h) g k) (reserve h.board) next k := by
  rw [(untouched ok mk reach).2]
  exact inherited ok mk old keep

omit mk in
theorem touches (busy : h.Busy u) (new : k∈h.board.new)
    (reach : Reached (reserve h.board) (selector h) (rack h.board) g ks) :
    ∃r,selector h g k=some r ∧ Pivot g (reserve h.board) k r ∧
      visit (reserve h.board) (selector h) g k=clear g (reserve h.board) k r :=
  Spine.selectedNew ok new reach (ok.visitedNonzero busy new)

#print axioms inherited
#print axioms untouched
#print axioms ready
#print axioms touches
end Heritage
end Gauge
end Reopen
end Exit
end PortChart

