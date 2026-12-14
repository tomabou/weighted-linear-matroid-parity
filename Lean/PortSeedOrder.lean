import PortSeedArrange
import PortLaneLayout

/-! Physical leaf j has the j-th member of the retained stable stream:
row senders, then column senders, direct before indirect. -/
namespace PortSeedPair
open Lean.Grind ParityCode PortChart
open PortRecordArena (Zone)
open PortDeadlineTree (Route)
open PortDeadlineHeap (head spine)
open PortRecordRoute (ord)
open PortLaunch.Records (ptr)
set_option maxHeartbeats 1200000

structure Pick where
  label : Nat
  direct : Bool
  row : Bool

def picks (row : Bool) (xs : List Nat) :=
  xs.flatMap (fun i => [Pick.mk i true row,Pick.mk i false row])

def schedule (xs ys : List Nat) := picks true xs ++ picks false ys

variable {F P : Type} {x y z : Ctrl F P} {n R i j k p a b c d q : Nat}
  {xs ys : List Nat} {r : Bool} {g : Zone} {tails : Bool → Bool → Nat}

theorem size (r) (xs : List Nat) : (picks r xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (picks r xs).length+2=2*(xs.length+1)
    omega

theorem scheduleSize (xs ys : List Nat) :
    (schedule xs ys).length=2*(xs.length+ys.length) := by
  rw [schedule,List.length_append,size,size];omega

theorem Pack.pick (h : Pack x q a b p c d r xs)
    (l : j<(picks r xs).length) :
    let e := (picks r xs)[j]
    Stored x (q+6*j) (a+j) (b+4*(j/2)) (ptr p e.label)
      (if e.direct then c else d) e.direct e.row := by
  induction xs generalizing j q a b with
  | nil => contradiction
  | cons i xs ih =>
    have first := h 0 (by simp)
    match j with
    | 0 => exact first.yes
    | 1 => exact first.no
    | j+2 =>
      have later : Pack x (q+12) (a+2) (b+4) p c d r xs := by
        intro t small
        have u := h (t+1) (by simpa using! small)
        rw [List.getElem_cons_succ,show q+12*(t+1)=q+12+12*t by omega,
          show a+2*(t+1)=a+2+2*t by omega,show b+4*(t+1)=b+4+4*t by omega] at u
        exact u
      rw [show q+6*(j+2)=q+12+6*j by omega,
        show a+(j+2)=a+2+j by omega,show b+4*((j+2)/2)=b+4+4*(j/2) by omega]
      exact ih later (j:=j) (by rw [size] at l ⊢;simp only [List.length_cons] at l;omega)

theorem pickSide (l : j<(picks r xs).length) : (picks r xs)[j].row=r := by
  have m := List.getElem_mem l
  obtain ⟨i,_,e⟩ := List.mem_flatMap.mp m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with e|e <;> rw [e]

theorem Rows.record (h : Rows x g tails xs ys) (l : j<(schedule xs ys).length) :
    let e := (schedule xs ys)[j]
    Stored x (g.Q+6*j) (g.leaf+j) (g.desc+4*(j/2)) (ptr g.p e.label)
      (tails e.direct e.row) e.direct e.row := by
  by_cases m : j<(picks true xs).length
  · simp only [schedule,List.getElem_append_left m]
    have eq := pickSide m
    have k := h.left.pick m
    simp only [eq] at k ⊢
    cases t : (picks true xs)[j].direct <;> simp only [t] at k <;> exact k
  have u := size true xs
  have a : j-(picks true xs).length<(picks false ys).length := by
    rw [schedule,List.length_append] at l;omega
  have k := h.right.pick a
  have eq := pickSide a
  have o : (picks true xs).length≤j := by omega
  simp only [schedule,List.getElem_append_right o,eq]
  simp only [eq,show g.Q+12*xs.length+6*(j-(picks true xs).length)=g.Q+6*j by omega,
    show g.leaf+2*xs.length+(j-(picks true xs).length)=g.leaf+j by omega,
    show g.desc+4*xs.length+4*((j-(picks true xs).length)/2)=g.desc+4*(j/2) by omega] at k
  cases t : (picks false ys)[j-(picks true xs).length].direct <;>
    simp only [t] at k <;> exact k

theorem Rows.route (h : Rows x g tails xs ys) (w : Route g.depth)
    (l : ord w<(schedule xs ys).length) :
    let e := (schedule xs ys)[ord w]
    Stored x (PortLaneLayout.record g.Q w) (g.heap.slot w) (head g.D 1 w)
      (ptr g.p e.label) (tails e.direct e.row) e.direct e.row := by
  have eq : PortLaneLayout.record g.Q w=g.Q+6*ord w := by
    rw [PortLaneLayout.record,PortRecordRoute.label,Nat.one_mul,Nat.add_sub_cancel_left]
  have atLeaf : g.heap.slot w=g.leaf+ord w := PortRecordRoute.slot g.R w
  have atHead : head g.D 1 w = g.desc+4*(ord w/2) := PortRecordRoute.first g.D w
  rw [eq,atHead,atLeaf]
  exact h.record l

theorem Cache.path (h : Cache g x) (w : Route g.depth) :
    PortDeadlineWalk.Chain x g.D (head g.D 1 w) (spine g.D g.R 1 w) ∧
    (spine g.D g.R 1 w).map PortDeadlineModel.Job.model=g.heap.jobs w ∧
    PortDeadlineSort.Sealed g.D g.Q (head g.D 1 w) (spine g.D g.R 1 w) := by
  have b := h.sep.winners
  have c : g.R+(2^g.depth-1)≤g.D := by unfold Zone.extent at b;rw [Nat.pow_succ] at b;omega
  obtain ⟨q,a⟩ := PortDeadlineHeap.resident h.sep.levels.1 c h.jobs w
  exact ⟨q,a,PortRecordRoute.sealed _ _ _ h.sep.descriptors w⟩

#print axioms size
#print axioms scheduleSize
#print axioms Pack.pick
#print axioms pickSide
#print axioms Rows.record
#print axioms Rows.route
#print axioms Cache.path

end PortSeedPair
