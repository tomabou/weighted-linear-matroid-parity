import WordCoupon
import WordTree

/-! An explicit *capacity* for price registration, indexed by the
concrete splice/request stream. This proves price-label counts for
the indicated schedule. It does not assert that a balanced index
maintains the requested prefixes in that many relink operations. -/
namespace WordOrbit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open WordAudit (Tick Trace)
variable {ls : List (Invoice F P)} {ts : List (Tick F P)}

inductive Kind where
  | clock
  | event
  | freeze (unit : Nat)
  | awaken (unit : Nat)
  | child (cut : Nat)

def jobs (m : Invoice F P) (depth : Nat) : List Kind :=
  let batch := 4+6*depth
  List.replicate m.patch.tick Kind.clock ++ List.replicate (8+6*depth) Kind.event ++
    m.patch.hide.flatMap (fun i=>List.replicate batch (.freeze i)) ++
    m.tick.units.flatMap (fun i=>List.replicate batch (.awaken i)) ++
    m.tick.children.flatMap (fun k=>List.replicate batch (.child k))

def slots (ls : List (Invoice F P)) (depth : Nat) :=
  (ls.flatMap (fun m => jobs m depth)).length

theorem repeat_count (xs : List Nat) (w : Nat) (kind : Nat→Kind) :
    (xs.flatMap (fun i=>List.replicate w (kind i))).length = w*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_replicate,ih,List.length_cons,
      Nat.mul_succ];omega

theorem total (ls : List (Invoice F P)) (depth : Nat) :
    slots ls depth =
      clocks ls+(8+6*depth)*ls.length+(4+6*depth)*(covered ls+exposed ls+marked ls) := by
  unfold slots clocks covered exposed marked
  induction ls with
  | nil => simp
  | cons m ls ih =>
    have hide := repeat_count m.patch.hide (4+6*depth) Kind.freeze
    have exp := repeat_count m.tick.units (4+6*depth) Kind.awaken
    have kids := repeat_count m.tick.children (4+6*depth) Kind.child
    rw [List.flatMap_cons,List.length_append,ih]
    simp only [jobs,List.length_append,List.length_replicate,hide,exp,kids,List.map_cons,
      List.flatMap_cons,List.length_cons,List.sum_cons,Nat.mul_succ,Nat.mul_add]
    omega

theorem Chain.cap (h : Chain a D y E bs ts ls) (track : Tracked u x D)
    (busy : 0<x.debt u) (depth : Nat) :
    slots ls depth ≤ 1024*grand u*(depth+1) := by
  rw [total]
  obtain ⟨e,c,f,g,l⟩ := h.bounds track busy
  have p := Nat.mul_le_mul_left (8+6*depth) e
  have q := Nat.mul_le_mul_left (4+6*depth)
    (show covered ls+exposed ls+marked ls≤12*grand u by omega)
  have r := Nat.add_le_add (Nat.add_le_add c p) q
  refine Nat.le_trans r ?_
  rw [Nat.mul_left_comm _ 32,Nat.mul_left_comm _ 12]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_one]
  rw [Nat.mul_comm depth (grand u)]
  omega

/-- Two temporal checkpoints suffice at the capacity level. At each
end allocate one label per raw axis, one per cut, one true-depth
prefix per axis, one stored shadow per axis, and one clock. -/
def reserve (x : Sheet F P) :=
  3*x.line.width+x.book.cs.length+1

theorem reserve_le (a : Ready sc u x) (track : Tracked u x D) :
    reserve x ≤ 21*grand u+1 := by
  obtain ⟨tag,act⟩ := track
  have bound := (a.state.bounded act).2
  have cuts := act.hist.place.bound act.hist.valid.final a.state.mounted.st.escrow.unique
  unfold reserve
  omega

theorem Chain.copies (h : Chain a D y E bs ts ls) (track : Tracked u x D)
    (busy : 0<x.debt u) (depth : Nat) :
    reserve x+slots ls depth+reserve y ≤ 1068*grand u*(depth+1) := by
  have cap := h.cap track busy depth
  have before := reserve_le a track
  obtain ⟨last,valid,_⟩ := h.accounts.1.driven.path.last track
  have final0 := reserve_le last valid
  have pos : 0<grand u := by
    rw [←RoundState.realCount _ a.state.even]
    cases eq : graph u with
    | nil =>
      unfold Sheet.debt at busy
      rw [eq] at busy
      exact False.elim (Nat.lt_irrefl 0 busy)
    | cons => simp
  rw [Nat.mul_succ,Nat.mul_assoc] at cap ⊢
  omega
#print axioms total
#print axioms Chain.cap
#print axioms Chain.copies
end WordOrbit
