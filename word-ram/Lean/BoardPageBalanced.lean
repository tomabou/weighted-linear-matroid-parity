import BoardPageAlternates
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
  (path : Thread s.desk.shelf w X Y es)
  (me : (x,y)∈es ∨ (y,x)∈es)

include a
theorem totalToll (raw : R⊆ends (graph u)) : price (toll w k) R=0 := by
  induction R with
  | nil => rfl
  | cons i R ih =>
    unfold price at *
    rw [List.map_cons,List.sum_cons,a.tollReal (raw List.mem_cons_self),
      ih (fun _ m=>raw (List.mem_cons_of_mem _ m))]
    rfl

omit a in
theorem crossToll (once : ∀l∈L,crosses (w.sets l) es=1) :
    cost (sep w.sets (tilt w k) L) es=price (tilt w k) L := by
  induction L with
  | nil => rw [cost_nil];rfl
  | cons l L ih =>
    rw [cost_cons,once _ List.mem_cons_self,ih (fun _ m=>once _ (List.mem_cons_of_mem _ m))]
    simp only [price,copies,List.map_cons,List.sum_cons,Int.add_zero]

include sheet path raw
theorem balanced : cost (sep w.sets (tilt w k) w.cs) es=price (toll w k) (ends es) := by
  rw [crossToll path.once,price_perm _ (path.use.1.trans sheet.axes),ParityOptimal.price_append,
    a.totalToll raw,Int.zero_add]
  exact (ParityOptimal.dummy_price _ _ _ _ (fun _ ml=>a.linkToll ml)).symm

include c no stock
theorem threadTight (e : Nat×Nat) (m : e∈es) : Binding w k e.1 e.2 := by
  apply ParityTight.binding _ (a.balanced sheet raw path) e m
  intro z mz
  exact a.payable c no stock ⟨.inl (path.use.2.2 _ mz),path.tight _ mz⟩

include me
theorem activeEdge : (w.wires s.desk).edge x y ∧ Binding w k x y := by
  rcases me with direct|reverse
  · exact ⟨⟨.inl (path.use.2.2 _ direct),path.tight _ direct⟩,a.threadTight c no stock sheet raw path _ direct⟩
  exact ⟨reverseEdge (i:=y) (j:=x) ⟨.inl (path.use.2.2 _ reverse),path.tight _ reverse⟩,
    other (a.threadTight c no stock sheet raw path _ reverse)⟩

include on
theorem endsHigh (away : w.sets k y=false) : High w k x :=
  (a.outerEdge c no on away).2.mp (a.activeEdge c no stock sheet raw path me).2

end Zone
end Slice

#print axioms Slice.Zone.endsHigh
end PortChart.Exit
