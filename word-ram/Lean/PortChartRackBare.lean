import PortChartRackLive

/-! The restored uncontracted units are canonical one-port sources or intact bare pairs; no touched residual is silently charged as an idle member. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

variable {routes : Nat→List Nat} {origin : Lex P}
variable (v : Vault sc u g w) (even : u.m%2=0)
include v

include even
variable {e : Nat×Nat}

theorem bareSecond (m : e∈graph u) (free : headKey w e.1=none) :
    role u g w routes e.2=role u g w routes e.1 := by
  obtain ⟨j,rfl⟩ := PortPivot.aligned even e m
  have right := (realGate v m).symm.trans free
  have dim : (pair j).1/2 = (pair j).2/2 := by change 2*j/2=(2*j+1)/2;omega
  rw [role,role,right,free,dim]

theorem bareSeed (m : e∈graph u) (free : headKey w e.1=none) :
    role u g w routes e.1=.plus ↔ single g.B e=true := by
  have h := freeBound v even (axisReal v (bothEnds m).1) free
  have eq : pair (e.1/2)=e := by
    obtain ⟨j,rfl⟩ := PortPivot.aligned even e m
    exact congrArg pair (show 2*j/2=j by omega)
  rw [plus,eq]
  exact ⟨fun x=>x.2.2,fun x=>⟨free,h,x⟩⟩

variable (seed : Residual sc u g w origin)
include seed

omit even in
theorem rootsFree (m : e∈graph u) (ex : single g.B e=true) : headKey w e.1=none := by
  refine List.find?_eq_none.mpr (fun k mk yes=>?_)
  rcases cabin_iff.mp yes with hit|eq
  · exact Bool.false_ne_true (((seed _ m ex).1 k mk).symm.trans hit)
  exact budNotReal v mk (bothEnds m).1 eq

theorem free : Free u (desk u g w origin routes) (marker u w) := by
  intro e m root
  exact (uncovered v even (axisReal v (bothEnds m).1)).mpr (rootsFree v seed m root)

theorem tandem (m : e∈graph u) (empty : marker u w (block u w e.1)=none) :
    Tandem (desk u g w origin routes) e.1 e.2 := by
  have on := bothEnds m
  have free := (uncovered v even (axisReal v on.1)).mp empty
  have same := bareSecond v even (routes:=routes) m free
  have side : decide (e.1∈g.rows)=decide (e.2∈g.rows) ↔ single g.B e=false := by
    rw [single]
    simp only [v.realRow on.1,v.realRow on.2]
    cases decide (e.1∈g.B) <;> cases decide (e.2∈g.B) <;> decide
  rcases bareIdle (u:=u) (routes:=routes) (g:=g) free with idle|active
  · have off := Bool.eq_false_iff.mpr (mt (bareSeed v even (routes:=routes) m free).mpr
      (by rw [idle];decide))
    refine .inl ⟨side.mpr off,?_,.inr idle⟩
    change role u g w routes e.1=reverseRole (role u g w routes e.2)
    rw [same,idle];rfl
  have src := (bareSeed v even m free).mp active
  refine .inr ⟨fun eq=>Bool.false_ne_true ((side.mp eq).symm.trans src),
    active,same.trans active,rfl,?_⟩
  intro j hit
  rcases hit with l|r
  · exact (seed _ m src).2.1 ((v.realRow on.2).mp (v.grounded.sparse.2 _ _ l).1)
  exact r ((seed _ m src).2.2.1 j)

theorem plain : Plain u (desk u g w origin routes) (marker u w) := by
  refine ⟨?_,?_,fun _ m e=>tandem v even seed m e⟩
  · intro i p _
    have on : role u g w routes i=.plus := p
    exact (uncovered v even (sourceAxis v even on)).mpr (plus.mp on).1
  intro i m off
  have bare := (uncovered v even m).mp off
  have small := freeBound v even m bare
  refine ⟨pair (i/2),PortLaunch.fullPair even small,?_⟩
  intro j _
  change block u w j=block u w i ↔ j=2*(i/2) ∨ j=2*(i/2)+1
  rw [cell v even bare small]
  omega

#print axioms free
#print axioms tandem
#print axioms plain
end Reopen
end Exit
end PortChart

