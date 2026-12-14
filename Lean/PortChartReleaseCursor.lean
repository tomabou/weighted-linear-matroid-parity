import PortArmEvict
import PortDispatch
import StencilPivotBuild

/-! The cursor word at D+9N is outside the live dictionary. At a capped
clock there is no outstanding augmenting walk. Store the sole masked
donor in this word; recover it by the literal unary tally before each
retirement, even when the intervening rank edit caused a reset. -/
namespace PortEpoch.Physical.Schur
open Lean.Grind StencilCode StencilPort StencilPivotCursor
  StencilQuiet ParityMachine
open StencilRelink (Buffer)
open StencilPivotFetch (locate)
open RollCode (Tape setI)
open RollKernel (Recipe)
open TensorBlocks (Table)
open PortBill (physical)
open FiveBound (width)
open FiveStore (Store eval)
open FiveStoreBudget (tick)
open PortChart.Exit.Sweeper.Evict (Trace)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F} {s v s₁ s₂ : Store F}
  {t : Table} {D N w d r i j k n c : Nat}

def route (N:Nat):=1+(N*(10+3)+2)+1
def park (t:Table) := locate t ;;ₜ .atom (.save 10 24)
def fetch (t:Table) := locate t ;;ₜ .atom (.get 20 10)

theorem keeping (b : Buffer t s N w D x) :
    ∃ y, Runs (locate t) x y (1+(N*(10+3)+2)) ∧ Hold x y ∧ y.ix 10=key D N ∧
      y.ix 22=x.ix 22 ∧ y.ix 23=x.ix 23 ∧ y.ix 24=x.ix 24 := by
  let z := act x (.mov 10 (header t+5))
  obtain ⟨y,⟨j,g,l⟩,q⟩ := RollTally.run z (by decide : 10≠4) (by decide : 1≠4) (by decide) 10
  have n : z.ix 1=N := b.live.factors.dim
  have r : z.ix 10=x.ix (header t+5) := rfl
  have ptr := b.ptr
  rw [n] at q l
  refine ⟨y,(Runs.atom x (.mov 10 (header t+5))).seq ⟨_,.part g,l⟩,
    ⟨?_,fun i _ _ => congrFun q.mem i⟩,?_,q.fixed _ (by decide) (by decide),
    q.fixed _ (by decide) (by decide),q.fixed _ (by decide) (by decide)⟩
  · intro k h
    unfold Fixed at h
    by_cases e : k=4
    · subst k;exact q.cursor.trans b.live.factors.rows.symm
    rw [q.fixed _ e (by omega)]
    simp [z,act,setI,put,show k≠10 by omega]
  rw [q.acc,r]
  unfold key;omega



theorem parkRun (b:Buffer t s N w D x) (space:key D N<x.ix (header t+1)) :
    ∃y,Runs (park t) x y (route N) ∧ Buffer t s N w D y ∧ Stable t N D x y ∧
      y.ix 22=x.ix 22 ∧ y.ix 23=x.ix 23 ∧ y.ix (key D N)=x.ix 24 := by
  obtain ⟨z,h,stay,read,i₀,j₀,k₀⟩:=keeping b
  obtain ⟨buf,frame⟩:=StencilShearOne.low b stay
  have lo:=StencilPivotCursor.floor b
  obtain ⟨post,sh⟩:=StencilPivotCursor.update buf (Nat.lt_of_lt_of_le space frame.base) (z.ix 24)
  refine ⟨_,h.seq (Runs.atom _ (.save 10 24)),?_⟩
  change Buffer _ _ _ _ _ (setI z (z.ix 10) (z.ix 24)) ∧ _
  simp only [act,read]
  refine ⟨post,(Stable.frame frame).trans sh,?_,?_,?_⟩
  · exact Eq.trans (show (setI z (key D N) (z.ix 24)).ix 22=z.ix 22 by
      simp [setI,put,show 22≠key D N by omega]) i₀
  · exact Eq.trans (show (setI z (key D N) (z.ix 24)).ix 23=z.ix 23 by
      simp [setI,put,show 23≠key D N by omega]) j₀
  simp [setI,put,k₀]

theorem fetchRun (b:Buffer t s N w D x) (stored:x.ix (key D N)=d) :
    ∃y,Runs (fetch t) x y (route N) ∧ Buffer t s N w D y ∧
      StencilRelink.Frame t N D x y ∧ y.ix 20=d := by
  obtain ⟨z,h,stay,read⟩:=StencilPivotFetch.find b
  let y:=act z (.get 20 10)
  have move:Hold z y:=by
    refine ⟨?_,fun _ _ _=>rfl⟩
    intro i m
    unfold Fixed at m
    simp [y,act,setI,put,show i≠20 by omega]
  obtain ⟨buf,frame⟩:=StencilShearOne.low b (stay.trans move)
  refine ⟨y,h.seq (Runs.atom _ (.get 20 10)),buf,frame,?_⟩
  change z.ix (z.ix 10)=d
  rw [read]
  have lo:=StencilPivotCursor.floor b
  exact (stay.1 _ (by unfold Fixed;omega)).trans stored

#print axioms keeping
#print axioms parkRun
#print axioms fetchRun
end PortEpoch.Physical.Schur
