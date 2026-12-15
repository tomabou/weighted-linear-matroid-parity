import PortChartGaugeLegacyBoard

/-! Every fresh pair retains its old membership pattern, up to swapping its endpoints. In particular the total charge on the ancestors of any key, touched or untouched, is unchanged. -/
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

omit [LE P] [DecidableLE P] in
theorem depthPerm (q : Nat→Lex P) (S : Nat→Nat→Bool) (i : Nat) (perm : X.Perm Y) :
    depth S q X i=depth S q Y i := by
  induction perm with
  | nil => rfl
  | cons x t ih => rw [depth,depth,ih]
  | swap x y xs => simp only [depth];grind
  | trans _ _ a b => exact a.trans b

omit [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q] in
theorem choice (d : Proposal F Q) (k : Nat) :
    twin d k=((d.gate k).row,(d.gate k).col) ∨
      twin d k=((d.gate k).col,(d.gate k).row) := by
  unfold twin Proposal.active ParityConnectSlots.prepare
  split
  · exact .inl rfl
  unfold ParityConnectGate.turn
  split
  · exact .inl rfl
  exact .inr rfl

variable [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P]
    [Std.LawfulOrderLT P] {h : Harvest F P} (ok : h.Sound sc u s w)

include ok

theorem depthEq (live : i∈(rack h.board).axes) :
    Spine.depths (reserve h.board) i =
      Spine.depths h.ledger (h.ledger.copied h.front.desk.vacant i) := by
  let b := h.board
  change depth (mask b) b.p (PortChart.Exit.roster b) i = depth h.ledger.sets h.ledger.q h.ledger.cs _
  rw [depthPerm _ _ _ ok.annotation.rosterOrder]
  suffices ∀xs,depth (mask b) b.p xs i =
      depth h.ledger.sets h.ledger.q xs (h.ledger.copied h.front.desk.vacant i) from this _
  intro xs
  induction xs with
  | nil => rfl
  | cons l ls ih =>
    rw [depth,depth,maskAxis _ _ live,ih]
    rfl

variable (mk : k∈h.board.cs)
include mk

omit [LT P] [Std.LawfulOrderLT P] in
theorem endpoints :
    let u := h.ledger.copied h.front.desk.vacant
    let old := h.ledger.link k
    let e := twin h.board k
    (u e.1=old.1 ∧ u e.2=old.2) ∨ (u e.1=old.2 ∧ u e.2=old.1) := by
  let base := ok.phase.base.escrow.toNetwork
  have door := base.gateway h.walk mk
  have same := base.proxy h.walk mk
  have left : h.ledger.copied h.front.desk.vacant (h.board.gate k).row=(h.ledger.link k).1 :=
    (congrArg _ door.1).trans same.1
  have right : h.ledger.copied h.front.desk.vacant (h.board.gate k).col=(h.ledger.link k).2 :=
    (congrArg _ door.2.1).trans same.2
  rcases choice h.board k with e|e
  · rw [e];exact .inl ⟨left,right⟩
  rw [e];exact .inr ⟨right,left⟩

theorem budAxis : bud (reserve h.board) k∈(rack h.board).axes := by
  obtain ⟨l,r⟩ := ok.annotation.twinIn mk
  rw [bud]
  split
  · exact r
  exact l

theorem copyBud :
    h.ledger.copied h.front.desk.vacant (bud (reserve h.board) k)=bud h.ledger k := by
  have own := (ok.phase.base.escrow.toNetwork.own _ mk _ mk).mpr rfl
  have a : k∈(reserve h.board).cs := ok.annotation.rosterOrder.mem_iff.mpr mk
  have off := (exclusive ok.vault a).1
  have pair := endpoints ok mk
  change mask h.board k (bud (reserve h.board) k)=false at off
  rw [maskAxis _ _ (budAxis ok mk)] at off
  let c := h.ledger.copied h.front.desk.vacant
  let b := c (bud (reserve h.board) k)
  have alt : b=(h.ledger.link k).1 ∨ b=(h.ledger.link k).2 := by
    dsimp only [b,c]
    rw [bud]
    split
    · rcases pair with ⟨l,r⟩|⟨l,r⟩
      · exact .inr r
      exact .inl r
    rcases pair with ⟨l,r⟩|⟨l,r⟩
    · exact .inl l
    exact .inr l
  change h.ledger.sets k b=false at off
  change b=bud h.ledger k
  rw [bud]
  cases e : h.ledger.sets k (h.ledger.link k).1 <;>
    cases d : h.ledger.sets k (h.ledger.link k).2 <;> grind only

theorem ancestorEq :
    ancestorPay (reserve h.board) k=ancestorPay h.ledger k := by
  exact (depthEq ok (budAxis ok mk)).trans (congrArg (Spine.depths h.ledger) (copyBud ok mk))

#print axioms depthEq
#print axioms endpoints
#print axioms copyBud
#print axioms ancestorEq
end Heritage
end Gauge
end Reopen
end Exit
end PortChart

