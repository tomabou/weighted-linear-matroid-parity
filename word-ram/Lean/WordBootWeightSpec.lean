import WordBootLoader
import WordPriceScale

/-! Ordered integer primary line words for the initial scan. They are
constructed from the input weights by an absolute sum and one scalar
penalty; no pair powers appear in this bank. -/
namespace WordBootWeightSpec
open Lean.Grind ParityCode ParityPrice ParityPenalty WordSize
open PortController (slot Written grand)
open ParityPriceDigits (count)

variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P}

def mass (u : Input F P) (w : Nat → Int) : Nat := ((List.range u.g).map fun i => (w i).natAbs).sum
def line (u : Input F P) (w : Nat → Int) (j : Nat) : Int :=
  if j<u.g then w j else 2*(mass u w : Int)+1

def weightsOK (u : Input F P) (sc : Scalars P) (w : Nat → Int) : Prop :=
  ∀ i<u.g, (Axis.scalar sc).R (u.weight i) (w i+w i)

theorem mag (x : P) (z : Int) (h : (Axis.scalar sc).R x (z+z)) :
    (Axis.scalar sc).R (magnitude x) ((z.natAbs : Int)+(z.natAbs : Int)) := by
  classical
  have xz := Axis.ordered (sc:=sc) (Axis.scalar sc).zero h
  unfold magnitude
  split
  next hx =>
    have r : 0≤z := by rw [xz] at hx; omega
    have f : (z.natAbs : Int)=z := by omega
    simpa only [f] using h
  next hx =>
    have g : z≤0 := by rw [xz] at hx; omega
    have f : (z.natAbs : Int)= -z := by omega
    have e := (Axis.scalar sc).neg h
    simpa only [f,Int.neg_add] using e

omit [DecidableLE P] in
theorem total {A : Type} (xs : List A) (p : A → P) (f : A → Nat)
    (h : ∀ i ∈ xs, (Axis.scalar sc).R (p i) ((f i : Int)+(f i : Int))) :
    (Axis.scalar sc).R ((xs.map p).sum)
      (((xs.map f).sum : Int)+((xs.map f).sum : Int)) := by
  induction xs with
  | nil => exact (Axis.scalar sc).zero
  | cons x xs ih =>
    have a := h x List.mem_cons_self
    have b := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have c := (Axis.scalar sc).add a b
    change (Axis.scalar sc).R (p x+(xs.map p).sum) _
    simpa only [List.map_cons,List.sum_cons,Int.natCast_add,Int.add_left_comm,Int.add_comm,Int.add_assoc] using c

theorem radius_exact {w : Nat → Int} (h : weightsOK u sc w) :
    (Axis.scalar sc).R (radius u.G u.w) ((mass u w : Int)+(mass u w : Int)) := by
  unfold radius ParityBud.price Input.G mass
  simp only [List.map_map]
  apply total
  intro i m
  change (Axis.scalar sc).R (magnitude (u.weight ((2*i)/2))) _
  rw [show (2*i)/2=i by omega]
  exact mag _ _ (h i (List.mem_range.mp m))

theorem pad_exact {w : Nat → Int} (h : weightsOK u sc w) :
    (Axis.scalar sc).R (ParityPad.penalty u sc)
      ((2*(mass u w : Int)+1)+(2*(mass u w : Int)+1)) := by
  have e := radius_exact h
  have unit : (Axis.scalar sc).R sc.unitW (1+1) := by
    change sc.unitW+sc.unitW = ((1:Int)+1) • sc.unitW
    rw [IntModule.add_zsmul,IntModule.one_zsmul]
  have z := (Axis.scalar sc).add ((Axis.scalar sc).add e e) unit
  change (Axis.scalar sc).R ((radius u.G u.w + radius u.G u.w) + sc.unitW) _
  have a : ((mass u w : Int)+(mass u w : Int))+((mass u w : Int)+(mass u w : Int))+(1+1) =
      (2*(mass u w : Int)+1)+(2*(mass u w : Int)+1) := by omega
  rw [a] at z
  exact z

theorem main_exact {w : Nat → Int} (h : weightsOK u sc w)
    {x : Ctrl F P} (stamped : Written sc u x (grand u)) {j : Nat} (jok : j<count u) :
    (Axis.scalar sc).R (x.value (slot j)) (line u w j) := by
  have cap : j<grand u := by unfold grand; omega
  rw [(stamped j cap).1]
  apply (Axis.scalar sc).half
  rw [sc.halves,PortController.quote,line]
  split
  · exact h _ (by assumption)
  exact pad_exact h

theorem exact_order {w : Nat → Int} (h : weightsOK u sc w)
    {x : Ctrl F P} (stamped : Written sc u x (grand u)) {j l : Nat}
    (jok : j<count u) (lok : l<count u) :
    line u w j≤line u w l ↔ x.value (slot j)≤x.value (slot l) := by
  classical
  exact (Axis.ordered (main_exact h stamped jok) (main_exact h stamped lok)).symm

#print axioms exact_order
end WordBootWeightSpec
