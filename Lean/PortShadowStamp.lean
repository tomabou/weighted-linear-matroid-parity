import PortShadowCash
import PortStripsLayout
import PortChartGaugeControl

/-! Mark the live shadow and ordered strips in the post-pivot control
directory. Neither value space nor any third metadata word is changed. -/
namespace PortShadow
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Desk Frontline Book)
open PortArm (owner slot Directory)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortChart.Exit (Books velocity)
open PortScanArena (mark Arena)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortScrub (Start atStep atRun roles tags)
open PortClockShift (code)
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
open ParityGuard (Role)
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}
open PortGauge.Reroll (control controlEq seek seekFee seekRun)
open PortChart.Replay (many manyRun)

def pairWords : List Atom := [.save 35 23,.inc 35,.save 35 24]
def stamps := many 35 15 ;;ₚ block pairWords
def stamp (t : Table) := ((((PortRole.recover t ;;ₚ PortRoster.prep t) ;;ₚ atStep 24 36 32)
  ;;ₚ atStep 23 24 250) ;;ₚ seek t) ;;ₚ stamps

structure Stamped (x y : Ctrl F P) (Z D A : Nat) : Prop where
  index : ∀i,i<10∨36<i→i≠Z+15→i≠Z+16→y.index i=x.index i
  old : y.index (Z+15)=D
  order : y.index (Z+16)=A
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem stampsRun (sc : Scalars P) (u : Input F P) (cur : x.index 35=Z)
    (d₀ : x.index 23=D) (a₀ : x.index 24=A) (low : 49≤Z) :
    ∃y,Runs sc u stamps x y 18 ∧ Stamped x y Z D A := by
  let v := setI x 35 (x.index 35+15)
  have p : Runs sc u (many 35 15) x v 15 := manyRun sc u x _ _
  refine ⟨_,p.seq (straight sc u v pairWords),?_,?_,?_,rfl,rfl,rfl⟩
  · intro i l s t
    simp [pairWords,after,act,v,setI,put,cur,
      show 35≠Z+15 by omega,show i≠35 by omega,s,t]
  · simp [pairWords,after,act,v,setI,put,cur,show Z+15≠35 by omega,
      show 35≠Z+15 by omega,show 24≠Z+15 by omega,d₀]
  simp [pairWords,after,act,v,setI,put,cur,
      show 35≠Z+15 by omega,show 24≠Z+15 by omega,a₀]

theorem stampRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (ar : Arena t u R x) (size : x.index 1=physical u.n) :
    ∃y,Runs sc u (stamp t) x y (500*physical u.n+89) ∧
      Stamped x y (control t u.n) (base u.n R) (PortStrips.base u.n R) := by
  obtain ⟨v,p,g,_,root⟩ := PortScrub.fromBase sc sp ar
  obtain ⟨b,j,h⟩ := atRun sc u v 24 36 32 (by decide) (by decide)
  obtain ⟨c,k,m⟩ := atRun sc u b 23 24 250 (by decide) (by decide)
  have dim := (g.same 1 (by decide)).trans size
  have db := (h.fix 1 (by decide) (by decide)).trans dim
  have a : b.index 24=PortStrips.base u.n R := by rw [h.sum,root,dim,PortStrips.base,Nat.mul_comm]
  have d : c.index 23=base u.n R := by rw [m.sum,a,db];unfold PortStrips.base base;omega
  obtain ⟨e,l,f,s,keep⟩ := seekRun sc t u ((m.fix 1 (by decide) (by decide)).trans db)
  have lo : 49≤control t u.n := by
    have := StencilPivotWindow.ceiling t
    rw [controlEq];omega
  obtain ⟨y,o,t₀⟩ := stampsRun sc u s ((keep _ (by decide) (by decide)).trans d)
    ((keep 24 (by decide) (by decide)).trans ((m.fix _ (by decide) (by decide)).trans a)) lo
  refine ⟨y,((((p.seq j).seq k).seq l).seq o).mono (by rw [dim,db,PortGauge.Reroll.seekFee];omega),?_,
    t₀.old,t₀.order,?_,?_,?_⟩
  · intro i q lo hi
    rw [t₀.index i q lo hi,keep i (by omega) (by omega),m.fix i (by omega) (by omega),
      h.fix i (by omega) (by omega),g.same i q]
  · rw [t₀.field,f.field,m.field,h.field,g.field]
  · rw [t₀.val,f.val,m.val,h.val,g.val]
  · rw [t₀.res,f.res,m.res,h.res,g.res]

#print axioms stampsRun
#print axioms stampRun

end PortShadow
