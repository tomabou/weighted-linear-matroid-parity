import PortEpochResources
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortEpoch.Later
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortChart.Exit
open PortBill (physical)
open ForestLine.Executable (Desk Frontline)
open TensorBlocks (Table)
open PortPivot (Bid)
open PortPrefix (Book)
open PortController (grand)
open PortGauge.Reroll (control)
open BoardCalendar (Sample Log)
open PortLedger (cuts Record created)
open PortFreshPairs (demand)
open PortEpoch.Physical.Reader.Clean.Dawn (Ticket)
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {V W : Book F P} {t : Table} {x y : Ctrl F P}
  {g : Awake t sc u V x} {E : Record} {label : Nat→Nat} {pts : List (Sample F P)}
  {l : Log F P} {xs : List Nat} {i j k n m : Nat}

theorem AdvanceBy.take (h : AdvanceBy m xs) (r : Nat) : AdvanceBy m (xs.take r) := by
  induction xs generalizing m r with
  | nil => simp [AdvanceBy]
  | cons x xs ih =>
    cases r with
    | zero => simp [AdvanceBy]
    | succ r =>
      rw [AdvanceBy] at h
      rw [List.take_succ_cons,AdvanceBy]
      exact ⟨h.1,ih h.2 r⟩

theorem AdvanceBy.filter (c : Nat→Bool) (high : ∀j,m≤j→c j=true)
    (lo : n≤m) (r : Nat) : AdvanceBy m ((List.range' n r).filter c) := by
  induction r generalizing n m with
  | zero => simp [AdvanceBy]
  | succ r ih =>
    rw [List.range'_succ,List.filter_cons]
    split
    · rw [AdvanceBy]
      exact ⟨lo,ih (fun j l=>high j (by omega)) (Nat.succ_le_succ lo)⟩
    · exact ih high (show n+1≤m by
        have h : ¬m≤n:=fun q=>‹¬c n=true› (high n q)
        omega)

theorem AdvanceBy.queue (p : ∀i∈xs,i<2*m) (a b : Nat) :
    AdvanceBy m (PortFreshPairs.queue a b xs) := by
  unfold PortFreshPairs.queue PortFreshPairs.all
  rw [List.range_eq_range']
  refine AdvanceBy.take (AdvanceBy.filter _ ?_ (Nat.zero_le _) _) _
  intro i lo
  rw [PortFreshPairs.clear,decide_eq_true_eq]
  exact ⟨fun e=>by have:=p _ e;omega,fun e=>by have:=p _ e;omega⟩

variable {a b : Desk F P} {w z : Books P} {D : Record}

theorem Range.original (axis : ∀i∈a.shelf.axes,i<2*(grand u+emitted E))
    (key : ∀k∈w.cs,k<emitted E) :
    Range u a w E (PortFreshPairs.queue (physical u.n) (PortBill.lines u.m u.n) a.shelf.axes) :=
  ⟨axis,key,AdvanceBy.queue axis _ _⟩

theorem Range.subset (h : Range u a w E xs)
    (axes : b.shelf.axes⊆a.shelf.axes) (keys : z.cs⊆w.cs)
    (same : emitted D=emitted E) : Range u b z D xs := by
  constructor
  · rw [same]
    exact fun _ m=>h.axis _ (axes m)
  · rw [same]
    exact fun _ m=>h.keys _ (keys m)
  · rw [same];exact h.queue

theorem Range.pop (h : Range u a w E (k::xs))
    (axes : ∀i∈b.shelf.axes,i∈a.shelf.axes ∨ i=2*k ∨ i=2*k+1)
    (keys : ∀i∈z.cs,i∈w.cs ∨ i≤Desk.spare w.cs)
    (up : emitted D=emitted E+1) : Range u b z D xs := by
  have q:=h.queue
  rw [AdvanceBy] at q
  have m:=boundSpare h.keys
  constructor
  · intro i p
    rcases axes i p with p|p|p
    · have := h.axis i p;omega
    · omega
    · omega
  · intro i p
    rcases keys i p with p|p
    · have:=h.keys i p;omega
    · omega
  · rw [up,←Nat.add_assoc];exact q.2

theorem Resources.nonempty (p : Resources g E label pts l xs) (legal : u.Legal) :
    xs≠[] := by
  have e:=emitted_le p.paid.active
  have a:=p.stock.stock.account
  have d:=(PortBill.dimensions legal.1 legal.2.1).1
  rw [←PortEpoch.dimension u] at a d
  unfold emitted at e
  unfold PortFreshPairs.quota at a
  intro eq
  rw [eq,List.length_nil] at a
  omega

#print axioms Range.original
#print axioms Range.pop
#print axioms Resources.nonempty
end PortEpoch.Later
