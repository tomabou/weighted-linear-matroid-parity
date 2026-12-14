import PortScrubEncode

/-! Pass three restores the unused endpoint names before any Store edit.
It carries the staging-sheet origin and computes stack/output pointers. -/
namespace PortScrub
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Exit.Sweeper (Cue Plays stage deck card order lane Within)
open PortChart.Exit.Sweeper.Driver (words tag program price)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {a b e : Cue} {cs ds es ls rs ps qs : List Cue} {D : Nat→Nat}
  {N T M B A n R i j k l p q : Nat} {f : Frontline F P}
open PortArm (owner slot pointer Directory)
open PortArm.Donor (Tagged)
open PortRoster (Roster Encoded Shows Slot)
open PortRoster.Stem (encode)
open PortChart.Exit (Station Books)
open PortScanArena (mark Arena)
open PortChart.Exit.Sweeper (scheduling stageEq deckSize axisCol)
open PortChart.Replay (hop jumped hopRun Untouched)
variable {r : Roster} {h₀ : Books P} {L : Nat}

def restoreBegin : List Atom := [.lit 10 0,.mov 12 17,.mov 18 28,.inc 18]
def restoreOne : List Atom := [.inc 10,.save 18 10,.inc 18,.inc 18]
def reindex := block restoreBegin ;;ₚ loop (.le 1 10) (block restoreOne)
def restore := reindex ;;ₚ atStep 25 12 1

structure Returned (T k : Nat) (x y : Ctrl F P) : Prop where
  step : y.index 10=k
  next : y.index 18=slot T k+1
  init : y.index 12=x.index 17
  keep : ∀ i,i≠10→i≠12→i≠18→ (∀ j,j<k→i≠slot T j+1) →y.index i=x.index i
  written : ∀ j,j<k→y.index (slot T j+1)=j+1
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

structure Copied (N T : Nat) (x y : Ctrl F P) : Prop where
  frame : Surround N T x y
  written : ∀ j,j<N→y.index (slot T j+1)=j+1
  keep : ∀ i,64≤i→ (∀ j,j<N→i≠slot T j+1) →y.index i=x.index i
  size : y.index 1=N
  work : y.index 16=workBase T N
  start : y.index 12=pad (workBase T N) N
  output : y.index 25=post (workBase T N) N
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem Returned.more (sc : Scalars P) (h : Returned T k x y) (lo : 64≤T) :
    Returned T (k+1) x (after sc y restoreOne) := by
  have p := h.next
  have m : 64≤y.index 18 := by rw [p];unfold slot;omega
  let a := setI y 10 (y.index 10+1)
  let b := setI a (y.index 18) (y.index 10+1)
  have n : b.index 18=y.index 18 :=
    (set_ne _ _ (show 18≠y.index 18 by omega)).trans rfl
  have keep (i : Nat) (u : i≠10) (v : i≠18) (e : i≠y.index 18) :
      (after sc y restoreOne).index i=y.index i := by
    change (setI (setI b 18 (b.index 18+1)) 18 (b.index 18+2)).index i=_
    rw [set_ne _ _ v,set_ne _ _ v]
    exact (set_ne _ _ e).trans (set_ne _ _ u)
  refine ⟨?_,?_,(keep _ (by decide) (by decide) (by omega)).trans h.init,?_,?_,
    h.field,h.val,h.res⟩
  · change b.index 10=_
    rw [show b.index 10=a.index 10 from set_ne _ _ (by omega)]
    change y.index 10+1=_
    rw [h.step]
  · change b.index 18+2=_
    rw [n,p]
    unfold slot;omega
  · intro i o r s a
    exact (keep i o s (by rw [p];exact a _ (by omega))).trans
      (h.keep i o r s (fun _ l=>a _ (by omega)))
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
  · refine (keep _ ?_ ?_ ?_).trans (h.written _ lt)
    all_goals unfold slot at p ⊢;omega
  rw [←p]
  change (setI (setI b 18 (b.index 18+1)) 18 (b.index 18+2)).index (y.index 18)=_
  rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  unfold b
  rw [set_eq,h.step]

theorem Returned.size (h : Returned T k x y) (lo : 64≤T) : y.index 1=x.index 1 :=
  h.keep _ (by decide) (by decide) (by decide) (fun _ _=>by unfold slot;omega)

theorem reindexRun (sc : Scalars P) (u : Input F P) (lo : 64≤T)
    (size : x.index 1=N) (root : x.index 28=T) :
    ∃ y,Runs sc u reindex x y (6*N+5) ∧ Returned T N x y := by
  have first : Returned T 0 x (after sc x restoreBegin) := by
    refine ⟨rfl,?_,rfl,?_,fun _ h=>by omega,rfl,rfl,rfl⟩
    · change x.index 28+1=T+1
      rw [root]
    intro i a b c _
    simp only [restoreBegin,after,act]
    repeat rw [set_ne _ _ (by omega)]
  obtain ⟨y,r,p⟩ := iterate (sc:=sc) (u:=u) (n:=N) (d:=.le 1 10)
    (body:=block restoreOne) (k:=4) (fun i y=>Returned T i x y) first
    (fun i l y h=>by
      refine ⟨?_,_,straight sc u y restoreOne,h.more sc lo⟩
      rw [test,h.step,h.size lo,size];omega)
    (fun _ h=>by rw [test,h.step,h.size lo,size];omega)
  exact ⟨y,((straight sc u x restoreBegin).seq r).mono (by change 4+_≤_;omega),p⟩

theorem restoreRun (sc : Scalars P) (u : Input F P)
    (h : Printed N T (workBase T N) N x y f) (lo : 64≤T) :
    ∃ z,Runs sc u restore y z (10*N+8) ∧ Copied N T y z := by
  obtain ⟨a,r,b⟩ := reindexRun sc u lo h.size h.root
  obtain ⟨z,s,d⟩ := atRun sc u a 25 12 1 (by decide) (by decide)
  have j := (b.size lo).trans h.size
  have start : a.index 12=pad (workBase T N) N := b.init.trans h.ptr
  have k (i : Nat) (l : i<10 ∨ 36<i) (away : ∀ j,j<N→i≠slot T j+1) :
      z.index i=y.index i :=
    (d.fix i (by omega) (by omega)).trans (b.keep i (by omega) (by omega) (by omega) away)
  refine ⟨z,(r.seq s).mono (by omega),
    ⟨?_,d.field.trans b.field,d.val.trans b.val,d.res.trans b.res⟩,?_,
    fun i l=>k i (by omega),(d.fix _ (by decide) (by decide)).trans j,?_,
    (d.fix _ (by decide) (by decide)).trans start,?_⟩
  · intro i l out
    exact k i l (fun _ a=>by unfold slot;omega)
  · intro i l
    exact (d.fix _ (by unfold slot;omega) (by unfold slot;omega)).trans (b.written i l)
  · rw [d.fix _ (by decide) (by decide),b.keep _ (by decide) (by decide) (by decide)
      (fun _ _=>by unfold slot;omega),h.work]
  rw [d.sum,j,start]
  unfold pad post;omega

#print axioms Returned.more
#print axioms Returned.size
#print axioms reindexRun
#print axioms restoreRun

end PortScrub
