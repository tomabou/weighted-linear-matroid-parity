import PortOwnerAwake
import BoardChronicleReshape

namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
open PortRoster (Roster)
open PortRefresh (Prices Plan)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l r : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P} {rr : Roster}

theorem AwakeView.entry (e:AwakeView a d ms ds) (mi:i∈a.shelf.axes) (si:a.s.g.role i=.plus) :
    d.s.entry i=a.s.entry i:=e.gate _ mi si

theorem AwakeView.refresh (e:AwakeView a d ms ds) : AwakeView a (reshape a d) ms ds :=
  ⟨rfl,rfl,rfl,rfl,rfl,e.active,e.owns,e.together,e.prev,e.gate,e.tags,e.anchors⟩

variable [Field F] [DecidableEq F]

theorem AwakeView.scrub (e:AwakeView a d ms ds) (i r:Nat) :
    AwakeView (a.scrub i r) (reshape (a.scrub i r) (d.scrub i r)) ms ds :=
  ⟨rfl,rfl,rfl,rfl,rfl,e.active,e.owns,e.together,e.prev,e.gate,e.tags,e.anchors⟩

theorem AwakeView.swing (e:AwakeView a d ms ds) (mi:i∈a.shelf.axes) (si:a.s.g.role i=.plus) (r:Nat) :
    AwakeView (a.swing i r) (reshape (a.swing i r) (d.swing i r)) ms ds := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,e.active,e.owns,e.together,?_,?_,e.tags,e.anchors⟩
  · intro j mj sj
    change (d.s.prev (d.s.g.block j)).map (d.s.redirect i)=
      (a.s.prev (a.s.g.block j)).map (a.s.redirect i)
    have prev : d.s.prev (d.s.g.block j)=a.s.prev (a.s.g.block j):=by
      by_cases eq:a.s.g.block j=a.s.g.block i
      · rw [e.together j mj i mi eq,eq,e.prev i mi si]
      exact e.prev j mj (by simpa only [Desk.swing,Book.reorient,eq,ite_false] using sj)
    rw [prev]
    have dir:d.s.redirect i=a.s.redirect i:=by
      funext k
      rw [Book.redirect,Book.redirect,e.entry mi si]
    rw [dir]
  intro j mj sj
  change (if d.s.g.block j=d.s.g.block i then i else d.s.gate (d.s.g.block j))=
     (if a.s.g.block j=a.s.g.block i then i else a.s.gate (a.s.g.block j))
  simp only [e.same (i:=j) mj mi]
  split
  · rfl
  next ne => exact e.gate j mj (by simpa only [Desk.swing,Book.reorient,ne,ite_false] using sj)

theorem AwakeView.spin (e:AwakeView a d ms ds) (mi:i∈a.shelf.axes) (r:Nat) :
    ∀ j∈(a.swing i r).shelf.axes,(d.swing i r).s.g.role j=(a.swing i r).s.g.role j := by
  intro j mj
  change (d.s.reorient i).g.role j=(a.s.reorient i).g.role j
  simp only [Book.reorient,e.same (i:=j) mj mi,e.candidate,e.roles]

#print axioms AwakeView.entry
#print axioms AwakeView.scrub
#print axioms AwakeView.swing
#print axioms AwakeView.spin
end PortOwnerView
