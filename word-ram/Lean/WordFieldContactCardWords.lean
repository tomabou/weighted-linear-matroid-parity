import WordFieldContactRegion
import WordFieldContactMaskTape

namespace WordRAM.FieldCPU.ContactSeed.CardWords
open Lean.Grind ParityCode
open PortChart (Atom block instr after setI set_eq set_ne)
open ChartNative (Clean)
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000
set_option linter.unusedSectionVars false

def stream (dest : Nat) : List Nat → PortChart.Cmd
  | [] => PortChart.skip
  | r::rs => PortChart.seq (block [.save dest r,.inc dest]) (stream dest rs)
def appendCard := stream 24 [32,33,34,30]

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {sc : Scalars P} {X : Ctrl F P}

theorem streamRun (d : Nat) (ds : d<37) (rs : List Nat)
    (ok : ∀r∈rs, r<37 ∧ r≠d) (lo : 37≤X.index d) :
    ∃ Y,PortChart.Runs sc u (stream d rs) X Y (2*rs.length) ∧
      Y.index d=X.index d+rs.length ∧
      (∀j (hi : j<rs.length),Y.index (X.index d+j)=X.index rs[j]) ∧
      (∀i,i≠d→(i<X.index d∨X.index d+rs.length≤i)→Y.index i=X.index i) ∧
      Y.field=X.field ∧ Y.value=X.value ∧ Y.result=X.result := by
  induction rs generalizing X with
  | nil =>
    exact ⟨X,.skip _ _ _,by simp,fun _ e=>by simp at e,fun _ _ _=>rfl,rfl,rfl,rfl⟩
  | cons r rs ih =>
    let p := X.index d
    let A := setI X p (X.index r)
    let B := setI A d (p+1)
    have dp : d≠p := by omega
    have eA : A.index d=p := set_ne _ _ dp
    have eB : B.index d=p+1 := set_eq _ _ _
    have loB : 37≤B.index d := by rw [eB];omega
    have a : PortChart.Runs sc u (block [.save d r,.inc d]) X B 2 := by
      have run:=PortChart.straight sc u X [.save d r,.inc d]
      change PortChart.Runs sc u _ _ (setI A d (A.index d+1)) _ at run
      simpa only [eA,B,List.length_cons,List.length_nil] using run
    obtain ⟨Y,run,pos,records,far,f,v,out⟩ :=
      ih (X:=B) (fun j hj=>ok j (List.mem_cons_of_mem _ hj)) loB
    have dEq : Y.index d=X.index d+(r::rs).length := by rw [pos,eB];simp [p,Nat.add_assoc,Nat.add_comm]
    have bp : B.index p=X.index r := by
      rw [show B=setI A d (p+1) from rfl,set_ne _ _ (Ne.symm dp)]
      exact set_eq _ _ _
    have keep (j : Nat) (ne : j≠d) (off : j≠p) : B.index j=X.index j :=
      (set_ne _ _ ne).trans (set_ne _ _ off)
    have joined : PortChart.Runs sc u (stream d (r::rs)) X Y (2*(r::rs).length) := by
      exact (a.seq run).mono (show 2+2*rs.length≤2*(r::rs).length by simp;omega)
    refine ⟨Y,joined,dEq,?_,?_,f,v,out⟩
    · intro j h
      cases j with
      | zero =>
        change Y.index p = X.index r
        exact (far p (Ne.symm dp) (.inl (by rw [eB];omega))).trans bp
      | succ j =>
        have hj:j<rs.length := by simpa using h
        have v := records j hj
        rw [eB] at v
        have sel : (r::rs)[j+1]=rs[j] := rfl
        rw [sel,show X.index d+(j+1)=p+1+j by unfold p;omega]
        exact v.trans (keep _ (ok _ (List.mem_cons_of_mem _ (List.getElem_mem hj))).2
          (by have := (ok _ (List.mem_cons_of_mem _ (List.getElem_mem hj))).1;omega))
    intro i ne off
    have q : i<B.index d∨B.index d+rs.length≤i := by
      rw [eB]
      simp only [List.length_cons] at off
      omega
    have np : i≠p := by
      simp only [List.length_cons] at off
      omega
    exact (far _ ne q).trans (keep _ ne np)

#print axioms streamRun
end WordRAM.FieldCPU.ContactSeed.CardWords
