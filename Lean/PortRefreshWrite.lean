import PortRefreshSeed
/-! One actual label dereference recovers the current owner, not its
initial block or an inferred representative. -/
namespace PortRefresh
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
open PortScrub (atRun atStep)

def read : List Atom :=
  [.get 16 14,.inc 16,.inc 16,.inc 16,.get 16 16,.inc 16,.get 17 12,.mov 18 10,.inc 18]
def putWords : List Atom := [.save 10 16,.save 18 15,.save 13 17]
def more : List Atom := [.inc 10,.inc 10,.inc 12,.inc 13,.inc 14,.inc 14,.inc 15]
def write := block read ;;ₚ block putWords ;;ₚ block more

structure Wrote (x y : Ctrl F P) : Prop where
  block : y.index (x.index 10)=x.index (x.index (x.index 14)+3)+1
  raw : y.index (x.index 10+1)=x.index 15
  copy : y.index (x.index 13)=x.index (x.index 12)
  ptr : y.index 10=x.index 10+2
  roster : y.index 12=x.index 12+1
  tmp : y.index 13=x.index 13+1
  dirs : y.index 14=x.index 14+2
  next : y.index 15=x.index 15+1
  keep : ∀ i,i<10 ∨ 18<i → i≠x.index 10 → i≠x.index 10+1 → i≠x.index 13 → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
theorem readRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (a : 100≤x.index (x.index 14)) (b : 100≤x.index 12) :
    ∃ w,Runs sc u (block read) x w 9 ∧
      w.index 16=x.index (x.index (x.index 14)+3)+1 ∧ w.index 17=x.index (x.index 12) ∧
      w.index 18=x.index 10+1 ∧ (∀ i,i<16 ∨ 18<i→w.index i=x.index i) ∧
      w.field=x.field ∧ w.value=x.value ∧ w.result=x.result := by
  refine ⟨_,straight sc u x read,?_,?_,rfl,?_,rfl,rfl,rfl⟩
  · change (setI (setI (setI (setI x 16 (x.index (x.index 14))) 16 (x.index (x.index 14)+1)) 16
      (x.index (x.index 14)+2)) 16 (x.index (x.index 14)+3)).index
      (x.index (x.index 14)+3)+1=_
    repeat rw [set_ne _ _ (by omega)]
  · simp only [read,after,act]
    simp only [set_ne _ _ (show 17≠18 by decide),set_eq,set_ne _ _ (show 12≠16 by decide),
      set_ne _ _ (show x.index 12≠16 by omega)]
  intro i hi
  simp only [read,after,act]; repeat rw [set_ne _ _ (by omega)]

theorem putRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (a : 100≤x.index 10) (b : x.index 18=x.index 10+1) (c : x.index 18<x.index 13) :
    ∃ w,Runs sc u (block putWords) x w 3 ∧
      w.index (x.index 10)=x.index 16 ∧ w.index (x.index 18)=x.index 15 ∧
      w.index (x.index 13)=x.index 17 ∧
      (∀ i,i≠x.index 10→i≠x.index 18→i≠x.index 13→w.index i=x.index i) ∧
      w.field=x.field ∧ w.value=x.value ∧ w.result=x.result := by
  refine ⟨_,straight sc u x putWords,?_,?_,?_,?_,rfl,rfl,rfl⟩
  all_goals simp only [putWords,after,act]
  all_goals simp only [set_ne _ _ (show 13≠x.index 18 by omega),set_ne _ _ (show 13≠x.index 10 by omega),
    set_ne _ _ (show 17≠x.index 18 by omega),set_ne _ _ (show 17≠x.index 10 by omega),
    set_ne _ _ (show 18≠x.index 10 by omega),set_ne _ _ (show 15≠x.index 10 by omega)]
  all_goals try intros
  all_goals repeat rw [set_ne _ _ (by omega)]
  all_goals exact set_eq _ _ _

theorem moreRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    ∃ y,Runs sc u (block more) x y 7 ∧
      y.index 10=x.index 10+2 ∧ y.index 12=x.index 12+1 ∧
      y.index 13=x.index 13+1 ∧ y.index 14=x.index 14+2 ∧ y.index 15=x.index 15+1 ∧
      (∀ i,i<10 ∨ 15<i→y.index i=x.index i) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result := by
  refine ⟨_,straight sc u x more,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl⟩
  intro i hi
  simp only [more,after,act]; repeat rw [set_ne _ _ (by omega)]

theorem writeRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (a : 100≤x.index (x.index 14)) (b : 100≤x.index 12)
    (c : 100≤x.index 10) (d : x.index 10+1<x.index 13) :
    ∃ y,Runs sc u write x y 19 ∧ Wrote x y := by
  obtain ⟨w,m,tag,code,ptr,stay,wf,wv,wr⟩ := readRun sc u x a b
  have base := stay 10 (by decide)
  have tmp := stay 13 (by decide)
  obtain ⟨v,g,h,l,r,fix,vf,vv,vr⟩ := putRun sc u w (by omega) (by omega) (by omega)
  rw [base,tag] at h
  rw [ptr,stay _ (by decide)] at l
  rw [tmp,code] at r
  obtain ⟨y,e,p,q,t,u',i,same,yf,yv,yr⟩ := moreRun sc u v
  have low (i) (m : i<16) : v.index i=x.index i :=
    (fix i (by omega) (by omega) (by omega)).trans (stay i (.inl m))
  rw [low _ (by decide)] at p q t u' i
  exact ⟨y,m.seq (g.seq e),(same _ (by omega)).trans h,(same _ (by omega)).trans l,
    (same _ (by omega)).trans r,p,q,t,u',i,
    fun k lo u v s=>(same _ (by omega)).trans ((fix k (by omega) (by omega) (by omega)).trans
      (stay k (by omega))),yf.trans (vf.trans wf),yv.trans (vv.trans wv),yr.trans (vr.trans wr)⟩

#print axioms readRun
#print axioms putRun
#print axioms moreRun
#print axioms writeRun

end PortRefresh
