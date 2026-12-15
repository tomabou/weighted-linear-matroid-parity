import PortChartContactPosition
import PortChartGaugeGenerated
import PortChartGaugeRules
import PortChartGaugeParents
import PortChartGaugeReentry
import PortChartGaugeFully

set_option linter.unusedSectionVars false

/-!
# Signed, traversal-independent Gauge transport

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

namespace Heritage
open ForestLine.Executable (Proposal)
open ParityPeelPass (Gate hull Secure Before fix legal same local_change)
open ParityPeelMixed (Away current)
open ParityBR (Graph)
variable {Q : Type} [IntModule Q] [LE Q] [LT Q] {d : Proposal F Q}
  {G : Graph Nat} {A M N : Nat→Nat→F} {rs X Y R C : List Nat}
  {p q : Gate Nat} {ps qs : List (Gate Nat)}
variable {a₀ : Log F} {f : Pick F} {xs ys ks : List Nat}

variable [DecidableEq P] {base : Tray F}

variable [Std.IsLinearOrder P] [OrderedAdd P] [LT P]
    [Std.LawfulOrderLT P] {h : Harvest F P} (ok : h.Contact sc u)

include ok

theorem generatedContact (routes : MapBook)
    (reach : Reached (reserve h.board) (selector h) (rack h.board) g (k::ks))
    (choice : selector h g k=some r) (i : Nat) :
    i∈nextRoutes h routes k ↔ Eligible g (reserve h.board) (nextRoutes h routes) k r i :=
  recorded ok.vault.top routes reach choice i

theorem oldRoutesContact (routes : MapBook) (mk : k∈h.board.old) :
    nextRoutes h routes k=routes k := by
  have off : ∀g,selector h g k=none := fun _=>ite_eq_right (notNewContact ok mk)
  exact allOld (xs:=(reserve h.board).cs.reverse) _ _ (initialLog (rack h.board) routes) off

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

variable (busy : h.Busy u) {ks : List Nat}
include ok busy

theorem inZoneContact (mk : k∈h.board.new) :
    ∃i,i∈ends (graph u) ∧ (reserve h.board).sets k i=true := by
  obtain ⟨i,mi⟩ := List.exists_mem_of_ne_nil _ (ok.occupied busy mk)
  obtain ⟨selected,active⟩ := List.mem_filter.mp mi
  exact ⟨i,(ok.selectedReal.mp selected).1,
    (maskAxis h.board k (Spine.realAxisContact ok selected)).trans active⟩

theorem newRuleContact (words : NewWords sc u h routes) (mk : k∈h.board.new)
    (reach : Reached (reserve h.board) (selector h) (rack h.board) g (k::ks))
    (v : Vault sc u g (reserve h.board))
    (children : ∀j,Child (reserve h.board) j k→
      Settled sc u g (reserve h.board) (nextRoutes h routes) j) :
    Settled sc u (visit (reserve h.board) (selector h) g k)
      (reserve h.board) (nextRoutes h routes) k := by
  obtain ⟨r,choice,p₁,edit⟩ := touchesContact ok busy mk reach
  have spec := generatedContact ok routes reach choice
  have node := words g k ks r mk reach v choice p₁ children spec
  rw [edit]
  refine ⟨⟨fun i m=>((spec i).mp m).2.1,occupied v p₁.key children (inZoneContact ok busy mk) spec,?_⟩,
    covered v p₁ children spec⟩
  have same : g.B=h.board.B' := by
    obtain ⟨xs,_,rfl⟩ := reach
    exact (tour ok.vault (selector h) xs).realB
  rw [(done v p₁).1.realB,same]
  exact node

theorem ruleContact (old : ∀k∈h.ledger.cs,Settled sc u h.front.desk.shelf h.ledger routes k)
    (words : NewWords sc u h routes) :
    Rule sc u (reserve h.board) (selector h) (rack h.board)
      (Fitted sc u (reserve h.board) (nextRoutes h routes)) := by
  intro g k ks reach v m children
  change k∈(h.board.old++h.board.new).reverse at m
  rcases List.mem_append.mp (List.mem_reverse.mp m) with mk|mk
  · exact readyContact ok mk (old _ (labelContact ok mk)) (oldRoutesContact ok routes mk) reach
  exact newRuleContact ok busy words mk reach v (fun j c=>children j c.key c.ne c.below)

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

include ok

theorem linesContact (_mk : k∈h.board.cs) (mi : i∈ends (graph u)) :
    (reserve h.board).sets k i=h.ledger.sets k i :=
  (maskAxis h.board k (axisReal ok.vault mi)).trans (ok.realZone mi)

theorem parentContact (mj : j∈h.board.cs) (mk : k∈h.board.cs) :
    Below (reserve h.board).sets j k ↔ Below h.ledger.sets j k := by
  constructor
  · intro sub i m
    have hit := ok.annotation.below (ok.annotation.rosterOrder.mem_iff.mpr mj)
      (ok.annotation.rosterOrder.mem_iff.mpr mk) sub
    have src := ok.phase.base.escrow.toNetwork.loc.scope j mj i m
    have atJ : h.board.zones j i=true :=
      (h.ledger.oldZone (a:=h.front.desk) src j).trans m
    exact (h.ledger.oldZone (a:=h.front.desk) src k).symm.trans (hit _ atJ)
  intro sub
  exact maskChild (b:=h.board) (fun i m=>sub (h.ledger.copied h.front.desk.vacant i) m)

theorem childrenContact (mk : k∈h.board.cs) :
    Child (reserve h.board) j k ↔ Child h.ledger j k := by
  have perm := ok.annotation.rosterOrder
  constructor
  · intro c
    have mj := perm.subset c.key
    refine ⟨mj,c.ne,(parentContact ok mj mk).mp c.below,?_⟩
    intro l ml jl lk
    exact c.direct _ (perm.mem_iff.mpr ml) ((parentContact ok mj ml).mpr jl)
      ((parentContact ok ml mk).mpr lk)
  intro c
  refine ⟨perm.mem_iff.mpr c.key,c.ne,(parentContact ok c.key mk).mpr c.below,?_⟩
  intro l ml jl lk
  have old := perm.subset ml
  exact c.direct _ old ((parentContact ok c.key old).mp jl) ((parentContact ok old mk).mp lk)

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

variable (busy : h.Busy u) (old : ∀k∈h.ledger.cs,Settled sc u h.front.desk.shelf h.ledger routes k)
    (words : NewWords sc u h routes)

include ok busy old words

theorem manifestContact :
    ∀k∈(reserve h.board).cs,Settled sc u (post h routes) (reserve h.board) (nextRoutes h routes) k := by
  rw [postEq]
  exact certify ok.vault durable (ruleContact ok busy old words)

theorem reenterContact :
    let a := post h routes
    let f := stage u a (reserve h.board) h.front.desk.s.origin (nextRoutes h routes)
    Station sc u f (reserve h.board) ∧ Free u f.desk f.mark ∧ Roots sc u f ∧ a.B=h.board.B' ∧
      Tour sc u (reserve h.board) (selector h) (rack h.board) a (reserve h.board).cs.reverse := by
  rw [postEq]
  exact reset ok.vault ok.phase.even ok.residual (ruleContact ok busy old words)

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

namespace Shielded
variable {xs : List Nat} {pick : Pick F}
variable [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P]
    [Std.LawfulOrderLT P] {h : Harvest F P} (ok : h.Contact sc u)

include ok

theorem installedContact : Double (rack h.board) (reserve h.board) := by
  let b := h.board
  let q := ok.annotation
  have v : Vault sc u (rack b) (reserve b) := ok.vault
  intro k mk i on hit
  have m : k∈b.cs := q.rosterOrder.subset mk
  obtain ⟨port,loc⟩ := q.indexed m
  obtain ⟨_,left,right⟩ := ok.capital.full _ port
  obtain ⟨rowD,colE⟩ := endsOf v mk
  have line : (b.active k).row∈(rack b).rows := List.mem_append_right _ rowD
  have column : (b.active k).col∈(rack b).cols := List.mem_append_right _ colE
  have live := v.scope k mk i on
  change mask b k i=true at on
  rw [maskAxis b k live] at on
  have mark := (loc.same i).mpr on
  change Touch (rack b).M (if mask b k (twin b k).1 then (twin b k).2 else (twin b k).1) i at hit
  change i=(if mask b k (twin b k).1 then (twin b k).1 else (twin b k).2)
  rw [maskAxis b k (q.twinIn m).1,twin,(ParityConnectGate.side loc).1] at hit ⊢
  split at hit
  next e =>
    rw [ite_eq_left e]
    have nz := hit.resolve_left (fun bad=>Shelf.noCross v.grounded.sparse
      (v.grounded.sparse.2 _ _ bad).1 column)
    exact Classical.byContradiction (fun d=>nz (right i (mark.trans e) d))
  next e =>
    rw [ite_eq_right e]
    have nz := hit.resolve_right (fun bad=>Shelf.noCross v.grounded.sparse
      line (v.grounded.sparse.2 _ _ bad).2)
    exact Classical.byContradiction (fun d=>nz (left i (mark.trans (Bool.eq_false_iff.mpr e)) d))

theorem restoredContact (routes : Nat→List Nat) :
    Double (Heritage.post h routes) (reserve h.board) := by
  rw [Heritage.postEq]
  exact routine ok.vault (installedContact ok) (Heritage.selector h) (reserve h.board).cs.reverse

end Shielded
end Gauge
end Reopen
end Exit
end PortChart

#print axioms PortChart.Exit.Reopen.Gauge.Heritage.generatedContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.oldRoutesContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.inZoneContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.newRuleContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.ruleContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.linesContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.parentContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.childrenContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.manifestContact
#print axioms PortChart.Exit.Reopen.Gauge.Heritage.reenterContact
#print axioms PortChart.Exit.Reopen.Gauge.Shielded.installedContact
#print axioms PortChart.Exit.Reopen.Gauge.Shielded.restoredContact
