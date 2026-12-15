import WordAuditStable
import WordOrbit
namespace WordAudit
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
open Reopen (H)
open ParityBud (price)
open FiveIndexCost (depth)

theorem room {n:Nat} : n≤2^(depth n) := by
  have lo:n<2^(n.log2+1):=Nat.lt_log2_self
  exact Nat.le_trans (Nat.le_of_lt lo)
    (Nat.pow_le_pow_right (by decide) (by
      have h:=FiveIndexCost.monotone (show n≤2*n by omega)
      unfold depth;omega))

/-- Definitionally the predicate in PortDoorChoice.opens. -/
def opens (j t g i : Nat) (w : Books P) (L : List Nat) (routes : Nat→List Nat) :=
  if w.sets j g then i=g else w.sets j i=true ∧ (i=t ∨ i∈routes j) ∧
    H w i=H w t+price w.p L

def shortlist (w:Books P) (j t:Nat) (routes:Nat→List Nat) (axes:List Nat) :=
  axes.filter fun i=>w.sets j i && decide (i=t ∨ i∈routes j)

def door (d j t g:Nat) (w:Books P) (L:List Nat) (routes:Nat→List Nat) (axes:List Nat) :=
  if w.sets j g then (axes.find? (fun i=>decide (i=g)),0,0)
  else
    let rhs:=H w t+price w.p L
    search (H w) rhs d (shortlist w j t routes axes)

def test (j t g:Nat) (w:Books P) (L:List Nat) (routes:Nat→List Nat) (i:Nat) :=
  if w.sets j g then decide (i=g) else
    decide (w.sets j i=true ∧ (i=t ∨ i∈routes j) ∧ H w i=H w t+price w.p L)

theorem exactDoor (d j t g:Nat) (w:Books P) (L:List Nat) (routes:Nat→List Nat)
    (axes:List Nat) (fit:axes.length≤2^d) :
    let out:=door d j t g w L routes axes
    out.1=axes.find? (test j t g w L routes) ∧
    (∀i,test j t g w L routes i=true ↔ opens j t g i w L routes) ∧
    out.2.1≤axes.length*d ∧ out.2.2≤d+1 := by
  have ok:∀i,test j t g w L routes i=true ↔ opens j t g i w L routes:=by
    intro i
    unfold test opens
    split <;> simp
  intro out
  unfold out door
  split
  next yes => exact ⟨by exact congrArg (fun f=>axes.find? f) (funext fun i=>by simp [test,yes]),ok,Nat.zero_le _,Nat.zero_le _⟩
  next no =>
    have small:(shortlist w j t routes axes).length≤axes.length:=List.length_filter_le _ _
    obtain ⟨hit,cost,n⟩:=stable (H w) (H w t+price w.p L) d _
      (Nat.le_trans small fit)
    refine ⟨hit.trans ?_,ok,Nat.le_trans cost (Nat.mul_le_mul_right _ small),n⟩
    rw [shortlist,List.find?_filter]
    apply congrArg (fun f=>axes.find? f)
    funext i
    simp [test,no,matchKey,and_assoc]

theorem actualDoor (active:Tracked u x D) (ready:Ready sc u x)
    (j t g:Nat) (w:Books P) (L:List Nat) :
    let axes:=x.line.desk.shelf.axes
    let d:=depth (6*grand u)
    let out:=door d j t g w L x.routes axes
    out.1=axes.find? (test j t g w L x.routes) ∧
    (∀i,test j t g w L x.routes i=true ↔ opens j t g i w L x.routes) ∧
    out.2.1≤6*grand u*d ∧ out.2.2≤d+1 := by
  intro axes d out
  obtain ⟨_,act⟩:=active
  have size:axes.length≤6*grand u:=(ready.state.bounded act).2
  obtain ⟨hit,ok,c,n⟩:=exactDoor d j t g w L x.routes axes (Nat.le_trans size room)
  exact ⟨hit,ok,Nat.le_trans c (Nat.mul_le_mul_right _ size),n⟩

#print axioms actualDoor
end WordAudit
