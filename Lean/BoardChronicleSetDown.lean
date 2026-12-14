import PortEpochSelectSetDown

namespace PortEpoch.Later.Selection
open Lean.Grind ParityCode ParityRectRun
open PortChart (Cmd addr Runs progEq)
open PortController (step program)
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

variable {p q:Nat→Program} {full:Program} {n lag:Nat}

def follow (p q:Nat→Program) (n:Nat) : Program := p n ++ q (n+(p n).length)

theorem SetDown.split (h:SetDown (follow p q) full n) :
    SetDown p full n ∧ SetDown q full (n+(p n).length) := by
  obtain ⟨pre,suff,anchor,eq⟩:=h
  constructor
  · exact ⟨pre,q (n+(p n).length)++suff,anchor,by simp only [eq,follow,List.append_assoc]⟩
  refine ⟨pre++p n,suff,?_,by simp only [eq,follow,List.append_assoc]⟩
  rw [anchor,addr,addr,List.length_append]
  omega

theorem SetDown.raw (h:SetDown p full n) :
    ∃front back:Program,n=front.length ∧ program full=front++p n++back := by
  obtain ⟨pre,suff,anchor,eq⟩:=h
  refine ⟨program pre,suff,?_,?_⟩
  · rw [anchor,progEq,List.length_append];rfl
  rw [progEq,progEq pre,eq]
  simp only [List.append_assoc]

variable {F P:Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc:Scalars P} {u:Input F P} {x y:Ctrl F P} {cmd:Cmd}

theorem SetDown.invoke (h:SetDown cmd.emit full n) (pc:x.pc=n) (r:Runs sc u cmd x y lag) :
    ∃j,Segment (step full sc u) x (jump y (n+(cmd.emit n).length)) j ∧ j≤lag := by
  obtain ⟨front,back,atPC,eq⟩:=h.raw
  obtain ⟨j,cap,body⟩:=r front back
  rw [←atPC,show jump x n=x from by rw [←pc];rfl] at body
  rw [step,eq,Cmd.length]
  exact ⟨j,body,cap⟩

theorem SetDown.done (h:SetDown (fun _=>[Inst.jump lag]) full n) (sc:Scalars P) (u:Input F P)
    (pc:x.pc=n) : Segment (step full sc u) x (jump x lag) 1 := by
  obtain ⟨front,back,atPC,eq⟩:=h.raw
  have e:=PortChart.jumpTo sc u x front back lag
  rw [←atPC,show jump x n=x from by rw [←pc];rfl] at e
  rw [step,eq,List.append_assoc,List.cons_append,List.nil_append]
  exact .go e (.stay _)

#print axioms SetDown.split
#print axioms SetDown.raw
#print axioms SetDown.invoke
#print axioms SetDown.done
end PortEpoch.Later.Selection
