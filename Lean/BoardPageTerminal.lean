import BoardPageBalanced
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

open PortPivot ParityLayout ParityBridge PortChart.Street
open ParityPriceRead (Enc)
open PortController (grand)
open ForestLine (coeff)
open Slice (HasPage RealPages RealPaths ChildPaths)
open ParityRoute (small)
open ForestChain (Good)
namespace Slice
variable {r : Nat} {disc : Disc} {f g z : Nat→Int}



namespace Zone
variable (a : Zone sc u s w k disc) (c : Child w j k) (no : ¬Lead s w k j)
  (real : x∈ends (graph u)) (on : w.sets k x=true) (off : w.sets j x=false)
local notation "G" => (Ground u w k)
local notation "S" => (coeff s.desk.shelf.B)
local notation "ls" => (List.range (grand u))
local notation "U" => (2*j+1)
local notation "T" => (w.wires s.desk)



open Reopen.Gauge.Spine (Panel Thread)
variable {X Y R : List Nat} {es : List (Nat×Nat)}
  (stock : Stack.Holds sc u s w routes)
  (sheet : Panel s.desk.shelf w X Y R)
  (raw : R⊆ends (graph u))
  (nz : price w.p (R.filter (w.sets k))≠0)
  (path : Thread s.desk.shelf w X Y es)
  (me : (x,y)∈es ∨ (y,x)∈es)

include a sheet nz path
theorem noIdentity (edge : (tip w k,bud w k)∈es ∨ (bud w k,tip w k)∈es) : False := by
  apply nz
  apply path.trivial a.vault a.slot sheet
  have bad : ((w.link k).2,(w.link k).1)∉es := by
    intro h
    obtain ⟨_,m⟩ := endsOf a.vault a.slot
    have col : (w.link k).2∈s.desk.shelf.cols := List.mem_append_right _ m
    have q : s.desk.shelf.M (w.link k).2 (w.link k).1≠0 := path.use.2.2 _ h
    exact Shelf.noCross a.vault.grounded.sparse (a.vault.grounded.sparse.2 _ _ q).1 col
  unfold tip bud at edge
  split at edge
  · exact edge.resolve_right bad
  exact edge.resolve_left bad

include c no stock raw me on
theorem terminal (away : w.sets k y=false) : InKid w k x := by
  rcases a.endsHigh c no on stock sheet raw path me away with rfl|kid
  · have hit := (a.activeEdge c no stock sheet raw path me).1
    have eq := (Reopen.Gauge.arrive a.vault a.slot hit.1).resolve_left
      (fun yes=>Bool.false_ne_true (away.symm.trans yes))
    subst y
    exact False.elim (a.noIdentity sheet nz path me)
  exact kid

end Zone
end Slice

#print axioms Slice.Zone.terminal
end PortChart.Exit
