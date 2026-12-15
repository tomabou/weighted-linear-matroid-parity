import WordFieldDirect
import WordCPUFork
namespace WordRAM.Native.Virtual.Direct
open Ordinary WordGram ParityCode ParityPrice Lean.Grind
open Probe (Lines nextpc)
set_option maxHeartbeats 520000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F:Type} [Field F] [DecidableEq F] {b f m n pc r w K:Nat} {H:File b}
  {V:Store} {M:Nat→Int} {σ:State b f} {prog:List Code} {C:Codec F f} {I:InputROM b f}

def body : List Code := [.lit .old 1,.lit .terms 4,.execute false code,.execute true code]

theorem execute (L:Lines b pc body prog) (pos:σ.pc.val=pc)
    (p:TripleTable H V M m r w K) (hit:atReg H.env .hit m)
    (room:Small b 8) (nz:0<m) :
    ∃Y,Run C I prog ⟨σ,H⟩ (.step ⟨go σ (pc+4),Y⟩) (172+26*m) ∧
      StateOf Y V M m r w K id (fun _=>0) m ∧
      atReg Y.env .hit m ∧ Y.main .gram=H.main .gram ∧ Y.aux .gram=H.aux .gram ∧
      ∀a,a≠.old→a≠.terms→Y.env a=H.env a:=by
  have cap:Small b (pc+4):=L.cap
  let A:File b:={H with env:=bind H.env .old 1}
  let B:File b:={A with env:=bind A.env .terms 4}
  let E:File b:={B with main:=init H.main m}
  let Y:File b:={E with aux:=init H.aux m}
  have f1:Fits b 1:=room.down (by decide)
  have f4:Fits b 4:=room.down (by decide)
  have u1:atReg B.env .old 1:=by simp [B,A,bind,atReg,decode f1]
  have u4:atReg B.env .terms 4:=by simp [B,bind,atReg,decode f4]
  have yh:atReg B.env .hit m:=by simpa [B,A,atReg,bind] using hit
  have a₀:fetch prog σ=.lit .old 1:=by unfold fetch;rw [pos];exact L.line 0 (by decide)
  have p₁:(next σ).pc.val=pc+1:=nextpc pos (cap.down (by omega))
  have p₂:(next (next σ)).pc.val=pc+2:=nextpc p₁ (cap.down (by omega))
  have p₃:(next (next (next σ))).pc.val=pc+3:=nextpc p₂ (cap.down (by omega))
  have a₁:fetch prog (next σ)=.lit .terms 4:=by unfold fetch;rw [p₁];exact L.line 1 (by decide)
  have a₂:fetch prog (next (next σ))=.execute false code:=by unfold fetch;rw [p₂];exact L.line 2 (by decide)
  have a₃:fetch prog (next (next (next σ)))=.execute true code:=by unfold fetch;rw [p₃];exact L.line 3 (by decide)
  have e:next (next (next (next σ)))=go σ (pc+4):=by
    unfold next go;dsimp only
    simp only [pos,idx_eq (cap.down (show pc+1≤pc+4 by omega)),idx_eq (cap.down (show pc+2≤pc+4 by omega)),
      idx_eq (cap.down (show pc+3≤pc+4 by omega))]
  refine ⟨Y,?_,⟨?_,valid _ room hit.small nz,valid _ room hit.small nz⟩,yh,
    preserved _ _ _ (by decide) (by decide),preserved _ _ _ (by decide) (by decide),?_⟩
  · rw [←e,show 172+26*m=1+(1+((80+(4+m*13)+1)+(80+(4+m*13)+1))) by omega]
    refine .more (s':=⟨next σ,A⟩) (p:=1) ?_
      (.more (s':=⟨next (next σ),B⟩) (p:=1) ?_
      (.more (s':=⟨next (next (next σ)),E⟩) (p:=80+(4+m*13)+1) ?_ (.one ?_)))
    · unfold Tick;simp only [a₀];exact .lit _ f1
    · unfold Tick;simp only [a₁];exact .lit _ f4
    · unfold Tick;simp only [a₂];exact .execute (build _ room u1 u4 yh)
    unfold Tick;simp only [a₃];exact .execute (build _ room u1 u4 yh)
  · refine ⟨?_,?_,⟨?_,?_⟩,?_,p.norm,p.size⟩
    · simpa [Y,E,B,A,atReg,bind] using p.br
    · simpa [Y,E,B,A,atReg,bind] using p.bw
    · intro t ht l hl d hd
      unfold get;change (init H.aux m .digit _ _ _).val=_
      rw [preserved _ _ _ (by decide) (by decide)];exact p.aux.digits t ht l hl d hd
    · intro t ht l hl d hd
      unfold get;change (init H.aux m .gram _ _ _).val=_
      rw [preserved _ _ _ (by decide) (by decide)];exact p.aux.matrix t ht l hl d hd
    intro i hi
    unfold get;change (init H.main m .digit _ _ _).val=_
    rw [preserved _ _ _ (by decide) (by decide)];exact p.main i hi
  intro a u v;simp [Y,E,B,A,bind,u,v]
#print axioms execute
end WordRAM.Native.Virtual.Direct
