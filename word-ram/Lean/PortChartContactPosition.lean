import PortChartContactCross
import PortChartGaugeSpineLive
import PortChartGaugeLocate
import PortChartGaugeLineage
import PortChartGaugeHeritage
import PortChartGaugeOldShield
import PortChartGaugeOldPrice
import PortChartGaugeOldReady

set_option linter.unusedSectionVars false

/-!
# Signed, traversal-independent Position transport

The contact proofs below use the same cut, table and gauge operations
as the forward-only development but need no forward traversal witness.
-/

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

namespace Spine
open ForestLine.Executable (Proposal)
open ParityPeelPass (Gate)
open ParityShieldTerm (floorCost)
open ParityShieldDet (Uses)
open ParityBR (Graph)
variable {Q : Type} [IntModule Q] [LE Q] [LT Q] {d : Proposal F Q}
  {G : Graph Nat} {A M : Nat→Nat→F} {rs X Y R : List Nat} {es : List (Nat×Nat)}

variable [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P]
    [Std.LawfulOrderLT P] {h : Harvest F P} (ok : h.Contact sc u)
include ok

theorem labelsContact :
    (sites h.board).Perm ((h.board.R++h.board.Z)++ends (reserve h.board).ds) := by
  let d := h.board
  have l := ok.vault.layout
  have row : d.dummyRows.reverse=dr (reserve d).ds := l.1
  have col : d.dummyCols.reverse=dc (reserve d).ds := l.2
  refine (ParityPeel.swap d.Z d.dummyRows d.R d.dummyCols).trans
    (List.perm_append_comm.append (List.Perm.trans ?_ (split_dummy _)))
  rw [←row,←col]
  exact (List.reverse_perm _).symm.append (List.reverse_perm _).symm

theorem onShelfContact : sites h.board⊆(rack h.board).axes := by
  intro i m
  apply (rackAxes _).mem_iff.mpr
  exact List.mem_append.mpr ((List.mem_append.mp m).imp (fun mi=>(part ok.annotation).1 mi)
    (fun mi=>(part ok.annotation).2 mi))

theorem realAxisContact : h.board.R++h.board.Z⊆(rack h.board).axes := by
  intro i m
  exact onShelfContact ok ((labelsContact ok).mem_iff.mpr (List.mem_append_left _ m))

theorem realizedContact : Panel (rack h.board) (reserve h.board) (rows h.board) (cols h.board)
    (h.board.R++h.board.Z) := by
  let d := h.board
  have c := ok.annotation
  refine ⟨labelsContact ok,distinct c,(balanced c).1,?_,?_,table c ok.capital ok.dummyFree,?_,?_⟩
  · intro i m
    exact List.mem_append_right _ (List.mem_reverse.mp m)
  · intro i m
    exact List.mem_append_right _ (List.mem_reverse.mp m)
  · exact ok.visitedPay.trans (price_perm _ c.rosterOrder).symm
  intro k m
  exact (congrArg (·%2) (popEq (p:=mask d k) (q:=d.zones k) (X:=sites d)
    (fun _ mi=>maskAxis d k (onShelfContact ok mi)))).trans
      (ok.visitedOdd (c.rosterOrder.subset m))

theorem reachedContactContact {pick : Pick F} {ks : List Nat}
    (at₀ : Reached (reserve h.board) pick (rack h.board) g ks)
    (mk : k∈h.board.new)
    (nz : price h.board.signed ((h.board.R++h.board.Z).filter (h.board.zones k))≠0) :
    ∃ r,Pivot g (reserve h.board) k r := by
  have panel := (realizedContact ok).reach ok.vault at₀
  have m : k∈(reserve h.board).cs :=
    List.mem_reverse.mpr (List.mem_append_right _ mk)
  obtain ⟨before,_,rfl⟩ := at₀
  have next := (tour ok.vault pick before).vault
  apply panel.contact next m
  change price h.board.signed ((h.board.R++h.board.Z).filter (mask h.board k))≠0
  have e := List.filter_congr (p:=mask h.board k) (q:=h.board.zones k)
    (l:=h.board.R++h.board.Z) (fun _ mi=>maskAxis h.board k (realAxisContact ok mi))
  rwa [e]

end Spine
end Gauge
end Reopen
end Exit
end PortChart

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

namespace Spine
open ForestLine.Executable (Proposal)
open ParityPeelPass (Gate)
open ParityShieldTerm (floorCost)
open ParityShieldDet (Uses)
open ParityBR (Graph)
variable {Q : Type} [IntModule Q] [LE Q] [LT Q] {d : Proposal F Q}
  {G : Graph Nat} {A M : Nat→Nat→F} {rs X Y R : List Nat} {es : List (Nat×Nat)}

variable [DecidableEq P]

variable {h₀ : Depth P} {todo : List Nat}
variable (v : Vault sc u g w) (m : k∈w.cs)
include v m

omit v m in
theorem selectedNewContact [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {h : Harvest F P} {ks : List Nat}
    (ok : h.Contact sc u) (mk : k∈h.board.new)
    (reach : Reached (reserve h.board) (first (reserve h.board) h.board.new)
      (rack h.board) g ks)
    (nz : price h.board.signed ((h.board.R++h.board.Z).filter (h.board.zones k))≠0) :
    let v := reserve h.board
    let f := first v h.board.new
    ∃ r, f g k=some r ∧ Pivot g v k r ∧ visit v f g k=clear g v k r := by
  have exist := reachedContactContact ok reach mk nz
  obtain ⟨pre,_,rfl⟩ := reach
  have now := (tour ok.vault (first (reserve h.board) h.board.new) pre).vault
  exact selected now (List.mem_reverse.mpr (List.mem_append_right _ mk))
    (fun _ _=>rfl) mk exist

end Spine
end Gauge
end Reopen
end Exit
end PortChart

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

variable [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P]
    [Std.LawfulOrderLT P] {h : Harvest F P} (ok : h.Contact sc u)

include ok

theorem depthEqContact (live : i∈(rack h.board).axes) :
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
theorem endpointsContact :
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

theorem budAxisContact : bud (reserve h.board) k∈(rack h.board).axes := by
  obtain ⟨l,r⟩ := ok.annotation.twinIn mk
  rw [bud]
  split
  · exact r
  exact l

theorem copyBudContact :
    h.ledger.copied h.front.desk.vacant (bud (reserve h.board) k)=bud h.ledger k := by
  have own := (ok.phase.base.escrow.toNetwork.own _ mk _ mk).mpr rfl
  have a : k∈(reserve h.board).cs := ok.annotation.rosterOrder.mem_iff.mpr mk
  have off := (exclusive ok.vault a).1
  have pair := endpointsContact ok mk
  change mask h.board k (bud (reserve h.board) k)=false at off
  rw [maskAxis _ _ (budAxisContact ok mk)] at off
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

theorem ancestorEqContact :
    ancestorPay (reserve h.board) k=ancestorPay h.ledger k := by
  exact (depthEqContact ok (budAxisContact ok mk)).trans (congrArg (Spine.depths h.ledger) (copyBudContact ok mk))

end Heritage
end Gauge
end Reopen
end Exit
end PortChart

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

variable [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P]
    [Std.LawfulOrderLT P] {h : Harvest F P} (ok : h.Contact sc u)

variable (mk : k∈h.board.old)
include ok mk

theorem labelContact : k∈h.ledger.cs := ok.annotation.all.subset (List.mem_append_left _ mk)

omit [LT P] [Std.LawfulOrderLT P] in
theorem pinnedContact :
    (h.board.gate k).row=(h.ledger.link k).1 ∧
      (h.board.gate k).col=(h.ledger.link k).2 :=
  ok.phase.base.escrow.toNetwork.unvisited mk

theorem fixedContact : (reserve h.board).link k=h.ledger.link k := by
  change ((h.board.active k).row,(h.board.active k).col)=_
  rw [show h.board.active k=h.board.gate k from ParityConnectSlots.retained ok.annotation.scan mk,
    (pinnedContact ok mk).1,(pinnedContact ok mk).2]

theorem insideOldContact (mi : h.ledger.sets k i=true) :
    ParityPeelPass.inside (h.board.gate k) i := by
  have src := ok.phase.base.escrow.toNetwork.loc.scope k (labelContact ok mk) i mi
  apply ((ok.annotation.scan.ports _ (List.mem_append_left _ mk)).same _).mpr
  exact (h.ledger.oldZone (a:=h.front.desk) src k).trans mi

theorem sharedSiteContact (mi : h.ledger.sets k i=true) :
    i∈(rack h.board).axes ∧ i∉h.board.X++h.board.Y := by
  have nz := ok.phase.base.escrow.toNetwork.loc.scope k (labelContact ok mk) i mi
  have no : i∉h.board.X++h.board.Y :=
    fun m=>missed ok.annotation mk m (insideOldContact ok mk mi)
  have old : i∈((h.board.B++h.board.N)++(h.board.D++h.board.E))++(h.board.U++h.board.W) :=
    (formerOrder _ h.walk).subset nz
  refine ⟨(regroup (d:=h.board) ok.annotation.plan.labels.live).mem_iff.mpr
    (List.mem_append_left _ ((List.mem_append.mp old).resolve_right ?_)),no⟩
  intro h₁
  rcases List.mem_append.mp h₁ with a|a
  · exact no (List.mem_append_left _ (List.mem_append_right _ a))
  exact no (List.mem_append_right _ (List.mem_append_right _ a))

theorem oldSiteContact (mi : (reserve h.board).sets k i=true) : i∈h.front.desk.shelf.axes := by
  have ann := ok.annotation
  obtain ⟨live,yes⟩ := maskLive h.board mi
  have how := (regroup (d:=h.board) ann.plan.labels.live).subset live
  rcases List.mem_append.mp how with existing|fresh
  · exact (formerOrder _ h.walk).mem_iff.mpr (List.mem_append_left _ existing)
  have out := ParityConnect.exterior ann.labels mk
  rw [ann.S] at out
  exact False.elim (out i (List.perm_append_comm.subset fresh)
    (((ann.scan.ports _ (List.mem_append_left _ mk)).same _).mpr yes))

theorem sameMaskContact : (reserve h.board).sets k=h.ledger.sets k := by
  funext i
  by_cases active : h.ledger.sets k i=true
  · exact (maskAxis h.board k (sharedSiteContact ok mk active).1).trans
      (h.ledger.oldZone (a:=h.front.desk)
        (ok.phase.base.escrow.toNetwork.loc.scope _ (labelContact ok mk) _ active) k)
  by_cases m : (reserve h.board).sets k i=true
  · exact (maskAxis h.board k (maskLive _ m).1).trans
      (h.ledger.oldZone (a:=h.front.desk) (oldSiteContact ok mk m) k)
  exact (Bool.eq_false_iff.mpr m).trans (Bool.eq_false_iff.mpr active).symm

theorem sameBudContact : bud (reserve h.board) k=bud h.ledger k := by
  rw [bud,bud,sameMaskContact ok mk,fixedContact ok mk]

end Heritage
end Gauge
end Reopen
end Exit
end PortChart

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
variable [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P]
    [Std.LawfulOrderLT P] {h : Harvest F P} (ok : h.Contact sc u)

variable (mk : k∈h.board.old)
include ok mk

theorem outsideContact (mj : j∈h.front.desk.shelf.axes)
    (out : ¬ParityPeelPass.inside (h.board.gate k) j) :
    h.ledger.sets k j=false := by
  apply Bool.eq_false_iff.mpr
  intro active
  exact out (((ok.annotation.scan.ports _ (List.mem_append_left _ mk)).same _).mpr
    ((h.ledger.oldZone (a:=h.front.desk) mj k).trans active))

theorem cloakContact (silent : ¬exposed h.front.desk.shelf h.ledger k i) :
    Cloaked h.board.M h.board.beforeRows h.board.beforeCols (h.board.gate k) i := by
  have old := ok.phase.base.armed.ready.live.sparse
  have gate := old.2 _ _ (ok.cards.secure _ (labelContact ok mk)).1
  have hold := pinnedContact ok mk
  have stay (j : Nat) (mj : j∈h.front.desk.shelf.axes)
      (no : ¬ParityPeelPass.inside (h.board.gate k) j)
      (hit : Touch h.front.desk.shelf.M i j) : j=bud h.ledger k := by
    apply Classical.byContradiction
    intro ne
    apply silent
    exact ⟨j,by simp only [cabin,outsideContact ok mk mj no,decide_eq_false ne,Bool.false_or],hit⟩
  constructor
  · intro _ j mj no diff
    have col := (decks h).2.mem_iff.mpr mj
    apply Classical.byContradiction
    intro hit
    have e := stay j (List.mem_append_right _ col) no (.inl hit)
    rw [bud] at e
    split at e
    · exact diff (e.trans hold.2.symm)
    exact Shelf.noCross old gate.1 (e ▸ col)
  intro _ j mj no diff
  have row := (decks h).1.mem_iff.mpr mj
  apply Classical.byContradiction
  intro hit
  have e := stay j (List.mem_append_left _ row) no (.inr hit)
  rw [bud] at e
  split at e
  · exact Shelf.noCross old (e ▸ row) gate.2
  exact diff (e.trans hold.1.symm)

theorem survivedContact (mi : h.ledger.sets k i=true)
    (silent : ¬exposed h.front.desk.shelf h.ledger k i) :
    Silent h.board.table (h.board.gate k) i := by
  obtain ⟨_,f,_,only,sch,free,I,_,_,prod,_,_,_,leg,_⟩ := ok.after
  exact output ok.annotation mk (insideOldContact ok mk mi) (cloakContact ok mk silent)
    only sch free prod leg

theorem exposedBeforeContact (mi : (reserve h.board).sets k i=true)
    (hit : exposed (rack h.board) (reserve h.board) k i) :
    exposed h.front.desk.shelf h.ledger k i := by
  have old : h.ledger.sets k i=true := (sameMaskContact ok mk).symm ▸ mi
  apply Classical.byContradiction
  intro silent
  have hold := survivedContact ok mk old silent
  obtain ⟨j,off,actual⟩ := hit
  have no : ¬ParityPeelPass.inside (h.board.gate k) j := by
    intro yes
    have z := ((ok.annotation.scan.ports _ (List.mem_append_left _ mk)).same _).mp yes
    have live := (Shelf.places ok.vault.grounded.sparse actual).2
    have on : (reserve h.board).sets k j=true := (maskAxis _ _ live).trans z
    rw [cabin,on] at off
    contradiction
  have diff : j≠bud h.ledger k := by
    intro e
    have jt : cabin (reserve h.board) k j=true :=
      cabin_iff.mpr (.inr (e.trans (sameBudContact ok mk).symm))
    exact Bool.false_ne_true (off.symm.trans jt)
  have eq := pinnedContact ok mk
  have miss : h.ledger.sets k j=false := by
    apply Bool.eq_false_iff.mpr
    intro e
    exact no (insideOldContact ok mk e)
  have separate := (ok.phase.base.escrow.toNetwork.own _ (labelContact ok mk) _ (labelContact ok mk)).mpr rfl
  have far : j≠(h.ledger.link k).1 ∧ j≠(h.ledger.link k).2 := by
    unfold bud at diff
    cases a : h.ledger.sets k (h.ledger.link k).1 <;>
      cases b : h.ledger.sets k (h.ledger.link k).2 <;> grind only
  rcases actual with e|e
  · exact e (hold.1 _ no (fun a=>far.2 (a.trans eq.2)))
  exact e (hold.2 _ no (fun a=>far.1 (a.trans eq.1)))

end Heritage
end Gauge
end Reopen
end Exit
end PortChart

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

variable (ann : Annotated d G) (cap : Capital A rs d)

variable [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P]
    [Std.LawfulOrderLT P] {h : Harvest F P} (ok : h.Contact sc u)

variable (mk : k∈h.board.old)
include ok mk

theorem signContact (mi : place h.ledger k i) :
    ForestLine.coeff (rack h.board).B i=ForestLine.coeff h.front.desk.shelf.B i := by
  have e := basisSame ok.annotation (sharedSiteContact ok mk mi).2
  change ForestLine.coeff h.board.B' i=ForestLine.coeff h.board.B i
  rw [ForestLine.coeff,ForestLine.coeff,ParityGrowth.sign,ParityGrowth.sign]
  simp only [e]

theorem stableHContact (mi : h.ledger.sets k i=true) :
    H (reserve h.board) i=H h.ledger i := by
  have axis := ok.phase.base.escrow.toNetwork.loc.scope k (labelContact ok mk) i mi
  have group := ((decks h).1.append (decks h).2).subset axis
  have e := steady ok.annotation ok.capital group (sharedSiteContact ok mk mi).2
  have z := depthEqContact ok (sharedSiteContact ok mk mi).1
  rw [h.ledger.present (a:=h.front.desk) axis] at z
  exact minus e z

theorem budPriceContact :
    (reserve h.board).p (bud (reserve h.board) k) = h.ledger.p (bud h.ledger k) := by
  have ann := ok.annotation
  have pin := pinnedContact ok mk
  have slot := ann.plan.data.old _ (gateIn (d:=h.board) mk)
  rw [pin.1,pin.2] at slot
  rw [sameBudContact ok mk,bud]
  split
  · exact oldCol ann ok.capital (List.mem_append_right _ (List.mem_append_left _ slot.2))
      (List.mem_append_right _ (List.mem_append_left _ slot.2))
  exact oldRow ok.capital (List.mem_append_right _ (List.mem_append_left _ slot.1))
    (List.mem_append_right _ (List.mem_append_left _ slot.1))

theorem fixedStartContact : start (reserve h.board) k=start h.ledger k := by
  have e := ancestorEqContact ok (labelContact ok mk)
  have f : H (reserve h.board) (bud (reserve h.board) k)=H h.ledger (bud h.ledger k) :=
    minus (budPriceContact ok mk) e
  rw [start,start,e,f]

end Heritage
end Gauge
end Reopen
end Exit
end PortChart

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

variable [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P]
    [Std.LawfulOrderLT P] {h : Harvest F P} (ok : h.Contact sc u)

variable {ks : List Nat} {next : Nat→List Nat}
    (mk : k∈h.board.old)
    (old : Settled sc u h.front.desk.shelf h.ledger routes k)
    (keep : next k=routes k)
include ok mk

include old keep in
theorem inheritedContact : Settled sc u (rack h.board) (reserve h.board) next k := by
  have into (j : Nat) (m : place h.ledger k j) : place (reserve h.board) k j := by
    rw [place,sameMaskContact ok mk]
    exact m
  obtain ⟨node,live,normal,prices⟩ := old.1.node
  refine ⟨⟨?_,?_,node.region into,?_,?_,?_⟩,?_⟩
  · rw [keep,sameMaskContact ok mk]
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
    exact ⟨into j where₀,hit,eq.trans (signContact ok mk where₀).symm⟩
  · exact node.regionPrice into prices
      (fun _ m=>stableHContact ok mk (old.1.inner _ ((live _).mp m))) (fixedStartContact ok mk)
  intro i mi hit
  have key := exposedBeforeContact ok mk mi hit
  rw [keep]
  rw [sameMaskContact ok mk] at mi
  exact old.2 i mi key

theorem notNewContact : k∉h.board.new :=
  fun n=>(List.nodup_append.mp (ok.annotation.all.nodup_iff.mpr ok.annotation.ids)).2.2 _ mk _ n rfl

theorem untouchedContact (reach : Reached (reserve h.board) (selector h) (rack h.board) g (k::ks)) :
    g=rack h.board ∧ visit (reserve h.board) (selector h) g k=rack h.board := by
  obtain ⟨pre,order,rfl⟩ := reach
  change (h.board.old++h.board.new).reverse.reverse=pre++k::ks at order
  rw [List.reverse_reverse] at order
  have part : pre⊆h.board.old := by
    rcases List.append_eq_append_iff.mp order with ⟨xs,_,e⟩|⟨xs,e,_⟩
    · exact False.elim (notNewContact ok mk (e ▸ List.mem_append_right _ List.mem_cons_self))
    rw [e]
    exact fun _ m=>List.mem_append_left _ m
  have sub : ∀j∈pre,j∉h.board.new := fun _ m=>notNewContact ok (part m)
  have z : traverse (reserve h.board) (selector h) (rack h.board) pre=rack h.board := skips _ _ sub
  rw [z]
  exact ⟨rfl,Spine.untouched (notNewContact ok mk)⟩

include old keep in
theorem readyContact (reach : Reached (reserve h.board) (selector h) (rack h.board) g (k::ks)) :
    Settled sc u (visit (reserve h.board) (selector h) g k) (reserve h.board) next k := by
  rw [(untouchedContact ok mk reach).2]
  exact inheritedContact ok mk old keep

omit mk in
theorem touchesContact (busy : h.Busy u) (new : k∈h.board.new)
    (reach : Reached (reserve h.board) (selector h) (rack h.board) g ks) :
    ∃r,selector h g k=some r ∧ Pivot g (reserve h.board) k r ∧
      visit (reserve h.board) (selector h) g k=clear g (reserve h.board) k r :=
  Spine.selectedNewContact ok new reach (ok.visitedNonzero busy new)

end Heritage
end Gauge
end Reopen
end Exit
end PortChart

#print axioms PortChart.Exit.Reopen.Gauge.Spine.labelsContact
#print axioms PortChart.Exit.Reopen.Gauge.Spine.onShelfContact
#print axioms PortChart.Exit.Reopen.Gauge.Spine.realAxisContact
#print axioms PortChart.Exit.Reopen.Gauge.Spine.realizedContact
#print axioms PortChart.Exit.Reopen.Gauge.Spine.reachedContactContact
#print axioms PortChart.Exit.Reopen.Gauge.Spine.selectedNewContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.depthEqContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.endpointsContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.budAxisContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.copyBudContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.ancestorEqContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.labelContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.pinnedContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.fixedContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.insideOldContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.sharedSiteContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.oldSiteContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.sameMaskContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.sameBudContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.outsideContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.cloakContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.survivedContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.exposedBeforeContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.signContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.stableHContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.budPriceContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.fixedStartContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.inheritedContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.notNewContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.untouchedContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.readyContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.touchesContact
