import PortScrubMemory

/-! Literal four-output writer, including the two distinct low
registers that hold the cursor and the gate labels. -/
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

def draw (j : Nat) := block [.save 26 j,.inc 26]
def output := ((draw 18 ;;ₚ draw 19) ;;ₚ draw 20) ;;ₚ draw 21

structure Draw (x y : Ctrl F P) (j : Nat) : Prop where
  put : y.index (x.index 26)=x.index j
  inc : y.index 26=x.index 26+1
  same : ∀ i,i≠26→i≠x.index 26→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

structure Write (x y : Ctrl F P) (e : Cue) : Prop where
  ready : Line y (x.index 26) e
  inc : y.index 26=x.index 26+4
  same : ∀ i,i≠26→i<x.index 26 ∨ x.index 26+4≤i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

structure Ink (x : Ctrl F P) (e : Cue) : Prop where
  donor : x.index 18=e.donor
  stem : x.index 19=e.stem
  target : x.index 20=e.target
  tag : x.index 21=PortChart.Exit.Sweeper.Driver.tag e

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem drawRun (sc : Scalars P) (u : Input F P) (j : Nat) (hi : 128≤x.index 26) :
    ∃ y, Runs sc u (draw j) x y 2 ∧ Draw x y j := by
  refine ⟨_,straight sc u x [.save 26 j,.inc 26],?_,?_,?_,rfl,rfl,rfl⟩
  · simp only [after,act]
    rw [set_ne _ _ (by omega),set_eq]
  · simp only [after,act]
    rw [set_eq,set_ne _ _ (by omega)]
  intro i a b
  simp only [after,act]
  rw [set_ne _ _ a,set_ne _ _ b]

theorem outputRun (sc : Scalars P) (u : Input F P) (h : Ink x e) (hi : 128≤x.index 26) :
    ∃ y, Runs sc u output x y 8 ∧ Write x y e := by
  obtain ⟨v,r,a⟩ := drawRun sc u 18 hi
  have aa := a.inc
  obtain ⟨w,s,b⟩ := drawRun sc u (x:=v) 19 (by omega)
  have bb := b.inc
  obtain ⟨z,t,c⟩ := drawRun sc u (x:=w) 20 (by omega)
  have cc := c.inc
  obtain ⟨y,p,d⟩ := drawRun sc u (x:=z) 21 (by omega)
  refine ⟨y,((r.seq s).seq t).seq p,⟨?_,?_,?_,?_⟩,?_,?_,
    d.field.trans (c.field.trans (b.field.trans a.field)),
    d.val.trans (c.val.trans (b.val.trans a.val)),d.res.trans (c.res.trans (b.res.trans a.res))⟩
  · rw [d.same _ (by omega) (by omega),c.same _ (by omega) (by omega),
      b.same _ (by omega) (by omega),a.put,h.donor]
  · rw [←aa,d.same _ (by omega) (by omega),c.same _ (by omega) (by omega),
      b.put,a.same _ (by decide) (by omega),h.stem]
  · rw [show x.index 26+2=w.index 26 by omega,d.same _ (by omega) (by omega),
      c.put,b.same _ (by decide) (by omega),a.same _ (by decide) (by omega),h.target]
  · rw [show x.index 26+3=z.index 26 by omega,d.put,c.same _ (by decide) (by omega),
      b.same _ (by decide) (by omega),a.same _ (by decide) (by omega),h.tag]
  · rw [d.inc,cc,bb,aa]
  intro i g off
  rw [d.same i g (by omega),c.same i g (by omega),b.same i g (by omega),a.same i g (by omega)]

#print axioms drawRun
#print axioms outputRun

end PortScrub
