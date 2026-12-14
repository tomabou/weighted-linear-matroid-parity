import PortCopyWalk
/-! Visit the whole copy deck after counting the unchanged old labels.
Control is by physical end pointers; all costs are explicit. -/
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

theorem loopRun (sc : Scalars P) (u : Input F P) (lo : 49≤T) (hi : T+2*ps.length≤J)
    (fromAt : x.index 30=J) (toAt : x.index 27=T) (len : x.index 28=n)
    (endAt : x.index 41=J+7*ps.length) (d : stream N x J ps) :
    ∃ y,Runs sc u loopAll x y (17*ps.length+1) ∧ Patch x y T (T+2*ps.length) ∧
      y.index 28=n+2*ps.length ∧ Block y.index T (extra ps) := by
  induction ps generalizing J T n x with
  | nil =>
    have done : test x (.le 41 30) := by rw [test,fromAt,endAt,List.length_nil];omega
    exact ⟨x,Runs.stop sc u done card,Patch.refl _ _ _,len,trivial⟩
  | cons p ps ih =>
    rw [List.length_cons] at hi endAt ⊢
    have more : ¬test x (.le 41 30):=by rw [test,fromAt,endAt];omega
    obtain ⟨z,r,f,a,b,c,e,g⟩:=cardRun sc u lo (by omega) fromAt toAt len d.1
    have atEnd : z.index 41=J+7+7*ps.length:=by
      rw [f.ix 41 (by unfold fixed;decide) (.inl (by omega)),endAt];omega
    obtain ⟨y,s,q,m,k⟩:=ih (by omega) (by omega) b a c atEnd
      (shifted d.2 f (by omega) (by omega))
    have pp : Patch x y T (T+2*ps.length.succ) := by
      rw [show T+2*ps.length.succ=T+2+2*ps.length by omega]
      exact f.append q (by omega) (by omega)
    exact ⟨y,(Runs.again more r s).mono (by omega),pp,by omega,
      (q.high lo (.inl (by omega))).trans e,
      (q.high (by omega) (.inl (by omega))).trans g,k⟩

def two : List Atom := [.inc 27,.inc 28]
def advance := loop (.le 29 27) (block two)

/-- Count the old raw endpoint words until the saved address is hit. -/
theorem advanceRun (sc : Scalars P) (u : Input F P)
    (atT : x.index 27=T) (first : x.index 28=i) (last : x.index 29=T+n) :
    ∃ y,Runs sc u advance x y (4*n+1) ∧ Patch x y T T ∧
      y.index 27=T+n ∧ y.index 28=i+n ∧ y.index 30=x.index 30 := by
  induction n generalizing T i x with
  | zero =>
    have stop : test x (.le 29 27):=by rw [test,atT,last];omega
    exact ⟨x,Runs.stop sc u stop _,Patch.refl _ _ _,atT,first,rfl⟩
  | succ n ih =>
    have more : ¬test x (.le 29 27):=by rw [test,atT,last];omega
    let z:=after sc x two
    have r : Runs sc u (block two) x z 2:=straight sc u x _
    have a : z.index 27=T+1:=by simp [z,two,after,act,setI,put,atT]
    have b : z.index 28=i+1:=by simp [z,two,after,act,setI,put,first]
    have c : z.index 29=T+1+n:=by rw [show z.index 29=x.index 29 by rfl,last];omega
    obtain ⟨y,s,p,d,e,g⟩:= ih a b c
    have k : Patch x y T T:=by
      refine ⟨?_,p.field,p.val,p.result⟩
      intro l h _
      rw [p.ix l h (by omega)]
      unfold fixed at h
      simp only [z,two,after,act];repeat rw [set_ne _ _ (by omega)]
    exact ⟨y,(Runs.again more r s).mono (by omega),k,by omega,by omega,g⟩

#print axioms loopRun
#print axioms advanceRun
end PortCopyWalk
