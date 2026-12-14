import PortScrubPrimer

/-! One bounded-time fill of the outgoing-orientation table. -/
namespace PortScrub
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Exit.Sweeper (Cue Plays stage deck card order lane Within)
open PortChart.Exit.Sweeper.Driver (words tag program price)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
set_option maxHeartbeats 300000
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
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
theorem leftAge (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    ∃ y,Runs sc u (block growLeft) x y 7 ∧ y.field=x.field ∧ y.value=x.value ∧ y.result=x.result ∧
    y.index 10=x.index 10+1 ∧ y.index 12=x.index 12+1 ∧
    y.index 17=x.index 17+4 ∧ y.index 18=x.index 18+1 ∧
    ∀ i,i<10 ∨ i=11 ∨ i=16 ∨ 18<i→y.index i=x.index i := by
  refine ⟨_,straight sc u x growLeft,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i hi
  simp only [growLeft,after,act]
  repeat rw [set_ne _ _ (by omega)]

theorem rightAge (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    ∃ y,Runs sc u (block growRight) x y 7 ∧ y.field=x.field ∧ y.value=x.value ∧ y.result=x.result ∧
    y.index 18=x.index 18+1 ∧ y.index 19=x.index 19+4 ∧
    y.index 20=x.index 20+1 ∧ y.index 21=x.index 21+1 ∧
    ∀ i,i<18 ∨ 21<i→y.index i=x.index i := by
  refine ⟨_,straight sc u x growRight,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i hi
  simp only [growRight,after,act]
  repeat rw [set_ne _ _ (by omega)]

theorem ageRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    ∃ y,Runs sc u agePaint x y 14 ∧ y.field=x.field ∧ y.value=x.value ∧ y.result=x.result ∧
    y.index 10=x.index 10+1 ∧ y.index 12=x.index 12+1 ∧
    y.index 17=x.index 17+4 ∧ y.index 18=x.index 18+2 ∧ y.index 19=x.index 19+4 ∧
    y.index 20=x.index 20+1 ∧ y.index 21=x.index 21+1 ∧
    ∀ i,i<10 ∨ i=11 ∨ i=16 ∨ 21<i→y.index i=x.index i := by
  obtain ⟨v,a,b,c,d,l,r,p,q,g⟩ := leftAge sc u x
  obtain ⟨z,a',b',c',d',u',v',w',e',g'⟩ := rightAge sc u v
  exact ⟨z,a.seq a',b'.trans b,c'.trans c,d'.trans d,(g' 10 (by decide)).trans l,
    (g' 12 (by decide)).trans r,(g' 17 (by decide)).trans p,by rw [u',q],
    by rw [v',g _ (by decide)],by rw [w',g _ (by decide)],by rw [e',g _ (by decide)],
    fun _ lo=>(g' _ (by omega)).trans (g _ (by omega))⟩

theorem storeRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (a : 64≤x.index 18) (b : x.index 18<x.index 19) (d : x.index 19<x.index 29)
    (e : x.index 29<x.index 30) :
    ∃ y,Runs sc u (block storePaint) x y 4 ∧ y.field=x.field ∧ y.value=x.value ∧ y.result=x.result ∧
    y.index (x.index 19)=x.index 27 ∧ y.index (x.index 18)=x.index 17 ∧
    y.index (x.index 29)=x.index 10 ∧ y.index (x.index 30)=x.index 15 ∧
    ∀ i,i≠x.index 19→i≠x.index 18→i≠x.index 29→i≠x.index 30→y.index i=x.index i :=
  ⟨_,straight sc u x storePaint,rfl,rfl,rfl,storePaintRun sc x a b d e⟩

theorem inkRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (a : 64≤x.index 18) (b : x.index 18<x.index 19) (d : x.index 19<x.index 17)
    (_lr : 64≤x.index 12) (lt : 64≤x.index 20) (lu : 64≤x.index 21)
    (zero : x.index 11=0) (one : x.index 22=1) (three : x.index 23=3) :
    ∃ y,Runs sc u ink x y 39 ∧ Inked x y := by
  obtain ⟨w,h,g⟩ := wetRun sc u x lt lu zero one three
  have o := g.keep 18 (by decide)
  have i := g.keep 19 (by decide)
  have q := g.q
  have r := g.r
  obtain ⟨z,b₁,f₁,v₁,m₁,p₁,p₂,p₃,p₄,fix⟩ := storeRun sc u w (by omega) (by omega) (by omega) (by omega)
  rw [g.j,i] at p₁
  rw [g.keep 17 (by decide),o] at p₂
  rw [q,g.keep 10 (by decide)] at p₃
  rw [r,g.c] at p₄
  have cut (i : Nat) (l : i<13 ∨ 15<i ∧ i<27) : z.index i=x.index i :=
    (fix i (by omega) (by omega) (by omega) (by omega)).trans (g.keep _ (by omega))
  obtain ⟨y,b₂,f₂,v₂,m₂,e₁,e₂,e₃,e₄,e₅,e₆,e₇,same⟩ := ageRun sc u z
  refine ⟨y,(h.seq b₁).seq b₂,
    (same (x.index 19) (by omega)).trans p₁,(same (x.index 18) (by omega)).trans p₂,
    (same (x.index 17+1) (by omega)).trans p₃,(same (x.index 17+3) (by omega)).trans p₄,?_,?_,?_,?_,?_,?_,?_,?_,
    f₂.trans (f₁.trans g.field),v₂.trans (v₁.trans g.val),m₂.trans (m₁.trans g.res)⟩
  · rw [e₁,cut _ (by decide)]
  · rw [e₂,cut _ (by decide)]
  · rw [e₃,cut _ (by decide)]
  · rw [e₄,cut _ (by decide)]
  · rw [e₅,cut _ (by decide)]
  · rw [e₆,cut _ (by decide)]
  · rw [e₇,cut _ (by decide)]
  intro i lo h₁ h₂ h₃ h₄
  exact (same i (by omega)).trans ((fix i (by omega) (by omega) (by omega) (by omega)).trans
    (g.keep i (by omega)))

#print axioms leftAge
#print axioms rightAge
#print axioms ageRun
#print axioms storeRun
#print axioms inkRun

end PortScrub
