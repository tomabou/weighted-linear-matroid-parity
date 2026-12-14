import PortCopyVisit
/-! Fixed cursor preparation: locate the immutable control array, read
the old raw-label interval [Z[12],Z[13]) and recover the first gate
pointer from the unique past-the-end sentinel. -/
namespace PortCopyWalk
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortGauge.Form (Patch fixed write writeRun)
open PortGauge.Reroll (control seek seekRun controlFloor seekFee)
open PortChart.Replay (Untouched many manyRun)
open PortTwin (tip bud)
open PortCopyRoster (stream Header)
open ParityPeelPass (Gate)
open PeelArray (Block)
open TensorBlocks (Table)
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n Z H T : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {L : List Nat}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

def fetch : List Atom := [.get 27 35,.inc 35,.get 29 35,.lit 28 0,.get 30 41]
def command (t : Table) := seek t ;;ₚ many 35 12 ;;ₚ block fetch ;;ₚ advance
def fee (n l : Nat) := PortGauge.Reroll.seekFee n+12+5+(4*l+1)

theorem fetchRun (sc : Scalars P) (u : Input F P)
    (z0 : x.index 35=Z+12) (lo : 49≤Z) (start : x.index (Z+12)=T)
    (stop : x.index (Z+13)=T+n) (cur : x.index 41=E) (far : 49≤E)
    (sentinel : x.index E=J) :
    ∃ y,Runs sc u (block fetch) x y 5 ∧ Patch x y T T ∧
      y.index 27=T ∧ y.index 28=0 ∧ y.index 29=T+n ∧ y.index 30=J := by
  let v:=after sc x fetch
  have a : Runs sc u (block fetch) x v 5:=straight sc u x _
  refine ⟨v,a,⟨?_,rfl,rfl,rfl⟩,?_,?_,?_,?_⟩
  · intro l h _
    unfold fixed at h
    simp only [v,fetch,after,act];repeat rw [set_ne _ _ (by omega)]
  · simp [v,fetch,after,act,setI,put,z0,start]
  · rfl
  · simp [v,fetch,after,act,setI,put,z0]
    split <;> first | omega | exact stop | split <;> first | omega | exact stop
  simp [v,fetch,after,act,setI,put,cur];repeat first | omega | exact sentinel | split

theorem commandRun (sc : Scalars P) (t : Table) (u : Input F P)
    (size : x.index 1=physical u.n) (start : x.index (control t u.n+12)=T)
    (stop : x.index (control t u.n+13)=T+n) (cur : x.index 41=E) (far : 49≤E)
    (sentinel : x.index E=J) :
    ∃ y,Runs sc u (command t) x y (fee u.n n) ∧ Patch x y T T ∧
      y.index 27=T+n ∧ y.index 28=n ∧ y.index 30=J := by
  have lo:=controlFloor t u.n
  obtain ⟨v,r,fr,p,m⟩:=seekRun sc t u size
  let w:=setI v 35 (v.index 35+12)
  have g : Patch x w T T := by
    refine ⟨?_,fr.field,fr.val,fr.res⟩
    intro l h _
    unfold fixed at h
    exact (set_ne _ _ (by omega : l≠35)).trans (m _ (by omega) (by omega))
  obtain ⟨a,q,j,l,k,h,d⟩:=fetchRun sc u
    (show w.index 35=control t u.n+12 by unfold w;rw [set_eq,p]) lo
    ((g.high (by omega) (by omega)).trans start) ((g.high (by omega) (by omega)).trans stop)
    ((g.ix 41 (by unfold fixed;omega) (by omega)).trans cur) far
    ((g.high far (by omega)).trans sentinel)
  obtain ⟨b,s,i,a₁,a₂,a₃⟩:=advanceRun sc u l k h
  refine ⟨b,(r.seq ((manyRun sc u v 35 12).seq (q.seq s))).mono (by unfold fee;omega),
    (g.trans j).trans i,a₁,by omega,a₃.trans d⟩

#print axioms commandRun
end PortCopyWalk
