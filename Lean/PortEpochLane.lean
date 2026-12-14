import PortEpochBootBound
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The bounded allocator is a prefix of the clear-pair list, not an
arbitrary subset of unused slots.  Real pair support below g forces every
one of the first 6g clear pairs below 7g. -/
namespace PortStrips
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart (Job Cmd)
open PortBill (physical lines)
open PortAtlas (Cycle Panel BootBound)
open PortFreshPairs (queue all clear quota)
open FiveStore (Store eval)
open ForestLine.Executable (Desk)
open TensorBlocks (Table)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {orig x : Ctrl F P} {c b : Cycle F P} {t : Table}
    {s out : Store F} {rec : PortLedger.Record} {k g W : Nat} {xs : List Nat}

structure Lane (D : Job F P) (c : Cycle F P) (s : Store F) : Prop where
  high : ∀ i∈c.desk.shelf.axes,i<14*lines D.u.m D.u.n
  tail : ∀ l,c.desk.vacant≤l→StencilClipSpec.fresh (eval s) l l
  pool : ∀ k∈c.pool,k<7*lines D.u.m D.u.n
  keys : ∀ k∈c.purse.cs,k<c.purse.cs.length
  off : ∀ k,k∉c.purse.cs→c.purse.link k=(0,0)

theorem boundedSpare (h : ∀ i∈xs,i<g) : Desk.spare xs ≤ g := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    rw [Desk.spare]
    exact Nat.max_le.mpr ⟨h i List.mem_cons_self,ih (fun j a=>h j (List.mem_cons_of_mem _ a))⟩

theorem shortPool (size : 14*g≤W) (a : ∀i∈xs,i<2*g) (m : k∈queue W g xs) : k<7*g := by
  have n : W/2=g+6*g+(W/2-7*g) := by omega
  have ok : ((List.range (6*g)).map (g+·)).filter (clear xs)=(List.range (6*g)).map (g+·) := by
    apply List.filter_eq_self.mpr
    intro i mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact decide_eq_true ⟨fun e=>by have := a _ e;omega,fun e=>by have := a _ e;omega⟩
  have cap : 6*g≤((List.range (g+6*g)).filter (clear xs)).length := by
    rw [List.range_add,List.filter_append,ok,List.length_append,List.length_map,List.length_range]
    omega
  unfold queue all quota at m
  rw [n,List.range_add,List.filter_append,List.take_append_of_le_length cap] at m
  have := List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take m)).1
  omega

theorem launchLane (first : PortRosterBootPC.Ready t price D orig)
    (p : Panel t D orig c rec x) (a : BootBound t D orig c) :
    Lane D c (PortScanRecovered.start D) := by
  have eq : PortController.span D.u=2*lines D.u.m D.u.n := by
    have := D.even
    unfold PortController.span lines Input.n
    omega
  have high (j : Nat) (m : j∈c.desk.shelf.axes) : j<2*lines D.u.m D.u.n :=
    eq ▸ List.mem_range.mp (p.order.all.mem_iff.mpr m)
  refine ⟨fun i q=>by have := high i q;omega,?_,?_,?_,fun i _=>a.idle i⟩
  · intro l top
    have free : l∉c.desk.shelf.axes := fun m=>Nat.not_lt_of_ge top (Desk.spareGt m)
    rw [PortScanRecovered.start,FiveStore.initial_exact,←p.matrix]
    have box := p.actual.phase.base.armed.ready.table.sparse.2
    constructor
    · intro j
      exact Classical.byContradiction (fun e=>free (List.mem_append_left _ (box _ _ e).1))
    intro j
    exact Classical.byContradiction (fun e=>free (List.mem_append_right _ (box _ _ e).2))
  · rw [a.pool]
    intro k m
    apply shortPool _ _ m
    · have := (PortBill.dimensions D.legal.1 D.m).2
      change 32*lines D.u.m D.u.n≤D.N at this
      omega
    intro i e
    apply high
    rw [first.toSorted.panel] at e
    change i∈c.desk.shelf.rows++c.desk.shelf.cols
    rw [p.order.rows,p.order.cols]
    simpa [ForestLine.Executable.Shelf.axes,ForestLine.Executable.Shelf.rows,
      ForestLine.Executable.Shelf.cols] using e
  rw [p.blank]
  simp

#print axioms launchLane
end PortStrips

