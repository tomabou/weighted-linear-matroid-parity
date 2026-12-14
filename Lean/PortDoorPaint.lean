import PortDoorCycle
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


def stepOps : List Atom := [.inc 11,.inc 12,.get 15 15,.inc 16,.inc 17]
def bareOne := (bareRead ;;ₚ block [.save 17 21]) ;;ₚ block stepOps
def barePass := loop (.le 1 11) bareOne

theorem cycleStep (sc : Scalars P) (u : Input F P) (a : Cycle x B C U L N i) :
    ∃y,Runs sc u (block stepOps) x y 5 ∧ Untouched x y 11 17 ∧ Cycle y B C U L N (i+1) := by
  refine ⟨_,straight sc u x stepOps,
    ⟨by intro j p;simp only [stepOps,after,act];repeat rw [set_ne _ _ (by omega)],
    rfl,rfl,rfl⟩, a.dim,a.top,a.zero,?_,?_,a.hi,a.lo,?_,?_,?_⟩
  · change x.index 11+1=_;rw [a.pos]
  · change x.index 12+1=_;rw [a.mask,Nat.add_assoc]
  · simp only [stepOps,after,act]
    rw [set_ne _ _ (by decide),set_ne _ _ (by decide),set_eq]
    have lo:=a.tick
    rw [set_ne _ _ (by decide : (15:Nat)≠12),set_ne _ _ (by decide : (15:Nat)≠11)]
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),a.toggle]
  · change x.index 16+1=_;rw [a.floor,Nat.add_assoc]
  · change x.index 17+1=_;rw [a.dst,Nat.add_assoc]

theorem bareOneRun (sc : Scalars P) (u : Input F P) (a : Cycle x B C U L N i)
    (high:49≤C) (lo:49≤U) :
    ∃y,Runs sc u bareOne x y 20 ∧ Keep x y 10 21 (U+i) (U+i+1) ∧
      Cycle y B C U L N (i+1) ∧ y.index (U+i)=flatWord L x.index B C i := by
  obtain ⟨b,h,f,v,e⟩:=bareReadRun sc u a high
  let p:=setI b (U+i) (b.index 21)
  have put:Runs sc u (block [.save 17 21]) b p 1:=by
    have q:=straight sc u b [.save 17 21]
    simp only [after,act,v.dst] at q
    exact q
  have st : Cycle p B C U L N i:=v.move (fun j g=>set_ne _ _ (by omega))
  obtain ⟨y,run,q,new⟩:=cycleStep sc u st
  refine ⟨y,(h.seq put).seq run,⟨?_,q.field.trans f.field,q.val.trans f.val,q.res.trans f.res⟩,new,?_⟩
  · intro j d m
    exact (q.same _ (by omega)).trans ((set_ne _ _ (by omega)).trans (f.same _ (by omega)))
  exact (q.same _ (by omega)).trans ((set_eq _ _ _).trans e)

theorem barePassRun (sc : Scalars P) (u : Input F P) (a : Cycle x B C U L N 0)
    (lo:49≤B) (hi:49≤C) (low:B+N≤U) (high:C+N≤U) :
    ∃y,Runs sc u barePass x y (N*22+1) ∧ Keep x y 10 21 U (U+N) ∧
      ∀i,i<N→y.index (U+i)=flatWord L x.index B C i := by
  let I (i : Nat) (z : Ctrl F P) := Cycle z B C U L N i ∧ Keep x z 10 21 U (U+i) ∧
    ∀j,j<i→z.index (U+j)=flatWord L x.index B C j
  have start:I 0 x:=⟨a,Keep.refl _ _ _ _ _,fun _ l=>by omega⟩
  have step (i) (li:i<N) (y:Ctrl F P) (m:I i y) :
      ¬test y (.le 1 11) ∧ ∃z,Runs sc u bareOne y z 20 ∧ I (i+1) z:=by
    obtain ⟨z,run,f,c,e⟩:=bareOneRun sc u m.1 hi (by omega)
    refine ⟨?_,z,run,c,(m.2.1.span (by omega) (by omega) (by omega) (by omega)).trans
      (f.span (by omega) (by omega) (by omega) (by omega)),?_⟩
    · rw [test,m.1.dim,m.1.pos];omega
    intro j h
    by_cases je:j=i
    · subst j
      rw [e,flatWord,flatWord,m.2.1.same (B+i) (by omega) (by omega),m.2.1.same (C+i) (by omega) (by omega)]
    exact (f.same _ (by omega) (by omega)).trans (m.2.2 j (by omega))
  have done (y) (h:I N y) : test y (.le 1 11):=by rw [test,h.1.dim,h.1.pos];omega
  obtain ⟨z,run,_,f,g⟩:=iterate I start step done
  exact ⟨z,run,f,g⟩

#print axioms cycleStep
#print axioms bareOneRun
#print axioms barePassRun
end PortDoorExec
