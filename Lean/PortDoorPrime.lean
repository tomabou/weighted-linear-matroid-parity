import PortDoorPaint
namespace PortDoorExec
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk Cutout Fork)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
open PortChart.Exit.Doorway (flatWord)
open PortGauge.Trim.Yard (vault)
open PortDeadlineMerge (key)
open ParityPrice (Lex)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N O G R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {rr : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


open PortScrub (atRun atStep)
def cycleInit : List Atom := [.lit 10 0,.lit 11 0,.mov 12 41,.lit 13 14,.lit 14 13,.lit 15 13,.mov 16 26]
def prime := (atStep 17 37 4 ;;ₚ block cycleInit) ;;ₚ barePass

theorem primeRun (sc : Scalars P) (u : Input F P)
    (size:x.index 1=N) (start:x.index 37=A) (top:x.index 35=L)
    (bits:x.index 41=B) (floor:x.index 26=C)
    (lo:49≤B) (hi:49≤C) (low:B+N≤A) (high:C+N≤A) :
    ∃y,Runs sc u prime x y (29*N+11) ∧ Keep x y 10 21 (A+4*N) (A+5*N) ∧
      ∀i,i<N→y.index (A+4*N+i)=flatWord L x.index B C i := by
  obtain ⟨e,h,p⟩:=atRun sc u x 17 37 4 (by decide) (by decide)
  rw [size] at h
  let b:=after sc e cycleInit
  have f:Untouched x b 10 17:=by
    refine ⟨?_,p.field,p.val,p.res⟩
    intro j q
    unfold b
    simp only [after,cycleInit,act]
    repeat rw [set_ne _ _ (by omega)]
    exact p.fix _ (by omega) (by omega)
  have phase:Cycle b B C (A+4*N) L N 0:=by
    refine ⟨(f.same _ (by decide)).trans size,(f.same _ (by decide)).trans top,rfl,rfl,
      (p.fix 41 (by decide) (by decide)).trans bits,rfl,rfl,rfl,
      (p.fix 26 (by decide) (by decide)).trans floor,?_⟩
    change e.index 17=_
    rw [p.sum,start,size,Nat.mul_comm N,Nat.add_zero]
  obtain ⟨y,g,q,out⟩:=barePassRun sc u phase lo hi (by omega) (by omega)
  refine ⟨_,((h.seq (straight sc u e cycleInit)).seq g).mono
    (by change N*(4+3)+3+7+_≤_;omega),
    (Keep.small f (by decide) (by decide) _ _).trans
      (q.span (by decide) (by decide) (by omega) (by omega)),?_⟩
  intro i m
  rw [out _ m,flatWord,flatWord,f.same (B+i) (by omega),f.same (C+i) (by omega)]

#print axioms primeRun
end PortDoorExec
