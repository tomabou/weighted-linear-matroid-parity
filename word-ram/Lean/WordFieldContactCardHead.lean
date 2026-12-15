import WordFieldContactCardWords
namespace WordRAM.FieldCPU.ContactSeed.CardWords
open Lean.Grind ParityCode
open PortChart (block seq after setI act instr set_eq set_ne)
open ChartNative (Clean)
open ParityPeelPass (Gate)
set_option maxHeartbeats 900000
set_option maxRecDepth 8500
set_option linter.unusedSectionVars false

def endCard := block [.inc 24,.inc 24,.save 24 35,.inc 24]
def materialize := seq appendCard endCard

theorem clean : Clean materialize := by
  apply Clean.seq
  · change Clean (stream 24 [32,33,34,30])
    unfold stream
    apply Clean.seq (ContactPolish.blockClean _ (by simp [instr,Address.price]))
    apply Clean.seq (ContactPolish.blockClean _ (by simp [instr,Address.price]))
    apply Clean.seq (ContactPolish.blockClean _ (by simp [instr,Address.price]))
    apply Clean.seq (ContactPolish.blockClean _ (by simp [instr,Address.price]))
    exact .skip
  exact ContactPolish.blockClean _ (by simp [instr,Address.price])

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {sc : Scalars P} {X : Ctrl F P} {g : Gate Nat}
  {J M p : Nat}

theorem materializeRun (lo : 37≤J)
    (dst : X.index 24=J) (tip : X.index 32=PortTwin.tip g) (bud : X.index 33=PortTwin.bud g)
    (mode : X.index 34=(!g.tipRow).toNat) (ptr : X.index 30=p) (scratch : X.index 35=M) :
    ∃Y,PortChart.Runs sc u materialize X Y 12 ∧
      Y.index 24=J+7 ∧ Y.index J=PortTwin.tip g ∧ Y.index (J+1)=PortTwin.bud g ∧
      Y.index (J+2)=(!g.tipRow).toNat ∧ Y.index (J+3)=p ∧ Y.index (J+6)=M ∧
      (∀i,i≠24→i<J∨J+7≤i→Y.index i=X.index i) ∧
      Y.field=X.field ∧ Y.value=X.value ∧ Y.result=X.result := by
  obtain ⟨A,word,cur,records,frame,fd,vl,rs⟩:=streamRun (sc:=sc) (u:=u) (X:=X) 24 (by decide) [32,33,34,30]
    (by intro k hk; simp at hk; rcases hk with rfl|rfl|rfl|rfl <;> decide) (by rw [dst];exact lo)
  have pos : A.index 24=J+4 := by simpa [dst] using cur
  have val35 : A.index 35=M := (frame 35 (by decide) (.inl (by omega))).trans scratch
  let Y:=after sc A [.inc 24,.inc 24,.save 24 35,.inc 24]
  have endRun : PortChart.Runs sc u endCard A Y 4 := PortChart.straight sc u A _
  have e : Y=setI (setI (setI (setI A 24 (J+5)) 24 (J+6)) (J+6) M) 24 (J+7) := by
    unfold Y
    simp only [after,act,set_eq,set_ne _ _ (show (35:Nat)≠24 by decide),pos,val35]
    rw [set_ne _ _ (show (24:Nat)≠J+6 by omega),set_eq]
  have tail (i : Nat) (a : i≠24) (b : i≠J+6) : Y.index i=A.index i := by
    rw [e,set_ne _ _ a,set_ne _ _ b,set_ne _ _ a,set_ne _ _ a]
  have recs : (∀i (hi:i<[32,33,34,30].length),
      Y.index (J+i)=X.index ([32,33,34,30] : List Nat)[i]) := by
    intro i hi
    have lt : i<4 := hi
    rw [tail _ (by omega) (by omega),←dst]
    exact records i hi
  refine ⟨Y,word.seq endRun,by rw [e,set_eq],?_,?_,?_,?_,?_,?_,fd,vl,rs⟩
  · exact (recs 0 (by decide)).trans tip
  · exact (recs 1 (by decide)).trans bud
  · exact (recs 2 (by decide)).trans mode
  · exact (recs 3 (by decide)).trans ptr
  · rw [e,set_ne _ _ (show J+6≠24 by omega),set_eq]
  intro i ni off
  exact (tail _ ni (by omega)).trans (frame i ni (by rw [dst];simp only [List.length_cons,List.length_nil];omega))

#print axioms materializeRun
end WordRAM.FieldCPU.ContactSeed.CardWords
