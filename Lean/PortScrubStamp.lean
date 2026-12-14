import PortScrubSee

/-! A label now receives either a zero (not on the deck) or the unique
parent record pointer. The pointer and donor name occupy the two even
words of the four-word staging cell; odd words are read-only. -/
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
def markPair : List Atom := [.save 17 15,.save 29 20]
def slide : List Atom := [.inc 10,.inc 17,.inc 17,.inc 17,.inc 17,.inc 18,.inc 18]
def stamp := (examine ;;ₚ block markPair) ;;ₚ block slide

structure Stamped (x y : Ctrl F P) (M i : Nat) (f : Frontline F P) : Prop where
  parent : y.index (cell M i)=address f M i
  gate : y.index (cell M i+2)=f.desk.s.entry i
  step : y.index 10=x.index 10+1
  ptr : y.index 17=x.index 17+4
  src : y.index 18=x.index 18+2
  keep : ∀ j,j<10 ∨ j=11 ∨ j=16 ∨ j=22 ∨ j=28 ∨ 30<j→
    j≠cell M i→j≠cell M i+2→y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem markPairRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (lo : 64≤x.index 17) (next : x.index 29=x.index 17+2) :
    ∃ y,Runs sc u (block markPair) x y 2 ∧ y.index (x.index 17)=x.index 15 ∧
    y.index (x.index 29)=x.index 20 ∧ (∀ j,j≠x.index 17→j≠x.index 29→y.index j=x.index j) ∧
    y.field=x.field ∧ y.value=x.value ∧ y.result=x.result := by
  refine ⟨_,straight sc u x markPair,?_,?_,?_,rfl,rfl,rfl⟩
  · simp only [markPair,after,act]
    rw [set_ne _ _ (show 29≠x.index 17 by omega),set_ne _ _ (by omega),set_eq]
  · simp only [markPair,after,act]
    rw [set_ne _ _ (show 29≠x.index 17 by omega),set_eq,set_ne _ _ (by omega)]
  intro i a b
  simp only [markPair,after,act]
  rw [set_ne _ _ (show 29≠x.index 17 by omega),set_ne _ _ b,set_ne _ _ a]

theorem slideRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    ∃ y,Runs sc u (block slide) x y 7 ∧ y.index 10=x.index 10+1 ∧
      y.index 17=x.index 17+4 ∧ y.index 18=x.index 18+2 ∧
      (∀ j,j≠10→j≠17→j≠18→y.index j=x.index j) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result := by
  refine ⟨_,straight sc u x slide,rfl,rfl,rfl,?_,rfl,rfl,rfl⟩
  intro i a b c
  simp only [slide,after,act]
  repeat rw [set_ne _ _ (by omega)]

theorem stampRun (a : Station sc u f h₀) (w : Within N f)
    (m : Map N T M x f) (lo : 64≤T) (high : 64≤M)
    (slotAt : x.index 18=slot T i) (addr : x.index 17=cell M i) (bound : i<N)
    (zero : x.index 11=0) (one : x.index 22=1) :
    ∃ y,Runs sc u stamp x y 44 ∧ Stamped x y M i f := by
  obtain ⟨v,step,g⟩ := examineRun a w m lo high slotAt addr bound zero one
  have d := (g.keep 17 (by decide)).trans addr
  have e := g.addr
  rw [addr] at e
  have lower : 64≤cell M i := by unfold cell;omega
  obtain ⟨z,run,h,k,keep,fl,vl,rs⟩ := markPairRun sc u v (by omega) (by omega)
  rw [d,g.parent] at h
  rw [e,g.gate] at k
  rw [d,e] at keep
  obtain ⟨y,good,j₁,j₂,j₃,k',f',v',r'⟩ := slideRun sc u z
  refine ⟨y,(step.seq run).seq good,(k' _ (by omega) (by omega) (by omega)).trans h,
    (k' _ (by omega) (by omega) (by omega)).trans k,?_,?_,?_,?_,
    f'.trans (fl.trans g.field),v'.trans (vl.trans g.val),r'.trans (rs.trans g.res)⟩
  · rw [j₁,keep _ (by omega) (by omega),g.keep _ (by decide)]
  · rw [j₂,keep _ (by omega) (by omega),g.keep _ (by decide)]
  · rw [j₃,keep _ (by omega) (by omega),g.keep _ (by decide)]
  intro j l m n
  exact (k' j (by omega) (by omega) (by omega)).trans ((keep j m n).trans (g.keep j (by omega)))

#print axioms markPairRun
#print axioms slideRun
#print axioms stampRun

end PortScrub
