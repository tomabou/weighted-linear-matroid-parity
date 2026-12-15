import BoardPageCounterPrice
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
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

open PortPivot ParityLayout ParityBridge
namespace Harvest.Contact
local notation "B" => (reserve h.board)
local notation "A" => (h.restarted u routes)
variable (a : h.Contact sc u) (busy : h.Busy u)
  (p : Folios sc u h.front h.ledger routes) (both : Double h.front.desk.shelf h.ledger)
  (prior : Archive u h.front h.ledger routes storage)
  (mk : k∈h.board.new)
  (c : Child (reserve h.board) j k)
  (no : ¬ Slice.Lead (h.restarted u routes) (reserve h.board) k j)
  {disc : Disc} {m : Nat}




open Reopen.Gauge.Spine (Panel Thread)
variable {es : List (Nat×Nat)}
  (path : Thread (h.restarted u routes).desk.shelf (reserve h.board)
      (Spine.rows h.board) (Spine.cols h.board) es)
  (me : (x,y)∈es ∨ (y,x)∈es)
  (on : (reserve h.board).sets k x=true)
  (away : (reserve h.board).sets k y=false)

include a
theorem lastVault (r : Nat→List Nat) : Vault sc u (h.restarted u r).desk.shelf (B) := by
  change Vault sc u (post h r) (B)
  rw [postEq]
  exact (tour a.vault (selector h) (B).cs.reverse).vault

include path me
theorem pathEdge : ((B).wires (A).desk).edge x y := by
  rcases me with q|q
  · exact ⟨.inl (path.use.2.2 _ q),path.tight _ q⟩
  exact Slice.reverseEdge (i:=y) (j:=x) ⟨.inl (path.use.2.2 _ q),path.tight _ q⟩

include mk on away
theorem terminalRate : H (B) x-Reopen.Gauge.start (B) k=
    price (B).p ((h.board.R++h.board.Z).filter ((B).sets k)) :=
  Slice.Counter.terminalPrice (a.lastVault routes) (List.mem_reverse.mpr (List.mem_append_right _ mk))
    (a.counterPanel routes) path me on away

theorem terminalHeight : H (B) x=Reopen.Gauge.start h.ledger k := by
  have rate := a.terminalRate mk path me on away
  rw [deltaStartContact a (a.visitedFee mk).1] at rate
  have neg := reverseSigned (L:=h.cutReal k) (fun i mi=>a.flipped (List.mem_filter.mp mi).1)
  change _=price h.board.signed ((h.board.R++h.board.Z).filter (mask h.board k)) at rate
  have same := List.filter_congr (p:=mask h.board k) (q:=h.board.zones k)
    (l:=h.board.R++h.board.Z) (fun _ mi=>maskAxis h.board k (Spine.realAxisContact a mi))
  rw [same] at rate
  change _=price h.board.signed (h.cutReal k) at rate
  grind only

include busy
theorem terminalExposed : y≠(B).stalk k ∧ exposed (A).desk.shelf (B) k x := by
  have hit := a.pathEdge path me
  have diff : y≠bud (B) k := by
    intro eq
    subst y
    have z := (Docket.vault a.vault).noBud
      (List.mem_reverse.mpr (List.mem_append_right _ mk)) on hit.2
    exact a.nontrivialPanel busy mk ((a.terminalRate mk path me on away).symm.trans z)
  exact ⟨diff,y,by simp [cabin,away,diff],hit.1⟩

include c no
theorem crossesChild (newChild : j∈h.board.new) : (B).sets j x=true := by
  obtain ⟨z,r,row,inside,outside⟩ := Slice.Counter.crosses (path.once _ c.key)
  have hit := a.pathEdge path row
  have split : (B).sets k r=false := by
    apply Bool.eq_false_iff.mpr
    exact fun inK=>no ⟨z,r,inside,outside,(a.terminalExposed busy newChild path row inside outside).1,
      inK,hit⟩
  have same := Slice.Counter.single (path.once _ (List.mem_reverse.mpr (List.mem_append_right _ mk)))
    me on away row (c.below _ inside) split
  exact (congrArg ((B).sets j) same.1).trans inside

#print axioms terminalHeight
#print axioms terminalExposed

end Harvest.Contact

#print axioms Harvest.Contact.crossesChild
end PortChart.Exit
