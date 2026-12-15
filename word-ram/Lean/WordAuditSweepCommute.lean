import WordFieldSweep
namespace WordAudit.Canonical
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Sweeper
open ParityProjection (perform turn)
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u:Input F P} {sc:Scalars P} {s y z:Frontline F P} {w:Books P}
  {i j r d k h top:Nat} {name:Nat→Nat} {xs ys zs:List Nat}

abbrev Matrix (F:Type):=Nat→Nat→F
abbrev op (row:Bool) (d i r:Nat):ParityProjection.Op Nat:=⟨row,d,i,r⟩

theorem dist (x a b d f g:F):
    (x-a*b) - d*(f-a*g) = (x-d*f) - a*(b-d*g):=by grind

theorem independent (M:Matrix F) (b c:Bool)
    (iv:i≠j) (jd:j≠d) (ih:i≠h) (jr:j≠r) (ik:i≠k):
    perform (perform M (op b d i r)) (op c h j k)=
      perform (perform M (op c h j k)) (op b d i r):=by
  funext l t
  have dj:=Ne.symm jd
  have hi:=Ne.symm ih
  have rj:=Ne.symm jr
  have ki:=Ne.symm ik
  cases b <;>cases c <;>
    simp only [op,perform,turn,ParityProjection.col,iv,Ne.symm iv,dj,hi,rj,ki,Bool.false_eq_true,ite_false,ite_true]
  · by_cases e:t=j
    · subst t
      simp [Ne.symm iv]
    simp only [ite_eq_right e]
  · by_cases e:l=j <;> by_cases f:t=i <;>
      simp only [e,f,ite_true,ite_false] <;> exact dist _ _ _ _ _ _
  · by_cases e:l=i <;> by_cases f:t=j <;>
      simp only [e,f,ite_true,ite_false] <;> exact dist _ _ _ _ _ _
  by_cases e:l=j
  · subst l
    simp [Ne.symm iv]
  simp only [ite_eq_right e]

def step (s:Frontline F P) (i:Nat) (M:Matrix F):Matrix F:=
  match stage s i with
  | some r=>perform M (s.desk.clearOp i r)
  | none=>M

def before (s:Frontline F P) (i j:Nat):Prop:=stage s i≠some j

theorem commute (a:Station sc u s w) (p:before s i j) (q:before s j i) (M:Matrix F):
    step s j (step s i M)=step s i (step s j M):=by
  by_cases n:i=j
  · rw [n]
  unfold step
  cases e:stage s i with
  | none=>rfl
  | some r=>
    cases f:stage s j with
    | none=>rfl
    | some k=>
      obtain ⟨⟨pi,pr,_⟩,_⟩:=stageEq.mp e
      obtain ⟨⟨pj,pk,_⟩,_⟩:=stageEq.mp f
      have v:=a.armed.ready.live.book
      have neq (i j r:Nat) (pi:s.desk.s.g.role i=.plus)
          (pr:s.desk.s.prev (s.desk.s.g.block i)=some r) (pj:s.desk.s.g.role j=.plus):
          j≠s.desk.s.entry i:=by
        intro eq
        exact (v.parent _ _ pi pr).2.2.1 ((congrArg _ eq).symm.trans pj)
      exact independent M _ _ n (neq _ _ _ pi pr pj) (neq _ _ _ pj pk pi)
        (fun eq=>p (eq.symm ▸ e)) (fun eq=>q (eq.symm ▸ f))

#print axioms commute
end WordAudit.Canonical
