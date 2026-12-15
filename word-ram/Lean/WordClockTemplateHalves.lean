import WordAuditPaper
import WordAuditStroke
namespace WordAudit.Clock.Template
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}


def pair := (inc 8 ⋈ₛ inc 11) ⋈ₛ .test 15 8 (copy 8 8) (inc 8 ⋈ₛ inc 10)
def consume := Plot.loop 8 15 pair
def halve := clear 8 ⋈ₛ clear 10 ⋈ₛ clear 11 ⋈ₛ consume

theorem consumeAll (k:Nat) (s:Slots) (e:s 8+k=s 15):
    ∃t, Paint consume s t (8*k+1) ∧ t 10=s 10+k/2 ∧ t 11=s 11+(k-k/2) ∧
    ∀i,i≠8 → i≠10 → i≠11 → t i=s i:=by
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih=>
    cases k with
    | zero=>exact ⟨s,⟨_,.done (by omega),by decide⟩,rfl,rfl,fun _ _ _ _=>rfl⟩
    | succ k=>
      let u:=write (write s 8 (s 8+1)) 11 (s 11+1)
      have p:Paint (inc 8 ⋈ₛ inc 11) s u 2:=.join (.act _ _) (.act _ _)
      have u8:u 8=s 8+1:=rfl
      have u15:u 15=s 15:=rfl
      cases k with
      | zero=>
        have noop:Paint (copy 8 8) u u 1:=by
          have r:=Paint.act u (.mov (.reg 8) (.reg 8))
          have eq:action u (.mov (.reg 8) (.reg 8))=u:=by
            funext i;by_cases h:i=8<;>simp [action,result,Foreign.Weave.target,port,write,h]
          rw [eq] at r;exact r
        have h:Paint pair s u 4:=by
          exact p.join (Paint.branch_yes (i:=15) (j:=8) (by omega) noop)
        refine ⟨u,(Paint.more (i:=8) (j:=15) (k:=1) (by omega) h
          ⟨_,.done (by omega),by decide⟩).le (by decide),rfl,rfl,?_⟩
        intro i e8 _ e11;simp [u,write,e8,e11]
      | succ k=>
        let v:=write (write u 8 (u 8+1)) 10 (u 10+1)
        have t:Paint (inc 8 ⋈ₛ inc 10) u v 2:=.join (.act _ _) (.act _ _)
        have h:Paint pair s v 6:=by
          exact p.join (Paint.branch_no (i:=15) (j:=8) (by omega) t)
        obtain ⟨t,m,l,r,z⟩:=ih k (by omega) v (by simp [v,u,write];omega)
        refine ⟨t,(Paint.more (i:=8) (j:=15) (by omega) h m).le (by omega),?_,?_,?_⟩
        · rw [l];simp [v,u,write];omega
        · rw [r];simp [v,u,write];omega
        intro i e8 e10 e11
        rw [z i e8 e10 e11];simp [v,u,write,e8,e10,e11]

theorem halves (s:Slots):
    ∃t, Paint halve s t (8*s 15+4) ∧ t 10=s 15/2 ∧ t 11=s 15-s 15/2 ∧
    ∀i,i≠8 → i≠10 → i≠11 → t i=s i:=by
  let u:=write (write (write s 8 0) 10 0) 11 0
  obtain ⟨t,m,l,r,z⟩:=consumeAll (s 15) u (by simp [u,write])
  have a:Paint (clear 8) s (write s 8 0) 1:=.act _ _
  have g:Paint (clear 10) (write s 8 0) (write (write s 8 0) 10 0) 1:=.act _ _
  have h:Paint (clear 11) (write (write s 8 0) 10 0) u 1:=.act _ _
  refine ⟨t,(a.join (g.join (h.join m))).le (by omega),by simpa [u,write] using l,
    by simpa [u,write] using r,?_⟩
  intro i e8 e10 e11
  rw [z i e8 e10 e11];simp [u,write,e8,e10,e11]

#print axioms halves
end WordAudit.Clock.Template
