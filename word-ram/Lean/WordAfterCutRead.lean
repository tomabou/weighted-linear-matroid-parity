import WordAfterCutSource
import WordAfterCutPatch
namespace WordRAM.Native.Pane.AfterCut
open WordRAM WordRAM.Native Ordinary Low32
open WordRAM.Native.Probe (index Lines)
open WordBootAuxCPU (atPC)
open WordAudit.Foreign.Weave
open WordRAM.Native.Low32.Flat.Trie (Tree costAt)
set_option maxRecDepth 8500
set_option maxHeartbeats 1150000
set_option linter.unusedSectionVars false
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc h i z N P fee top x tip p n a :Nat}
  {C:Codec F f} {I:InputROM b f} {σ τ:State b f} {H J:File b} {prog:List Code}
  {s t:Slots} {rev:Bool}

def pick:=read 23 21 ⋈ₛ copy 22 23 ⋈ₛ inc 22 ⋈ₛ inc 22 ⋈ₛ read 22 22 ⋈ₛ inc 21

theorem pickShape (start:s 21=a) (loc:s a=h) (lo:26<h) (slot:s (h+2)=x):
    ∃t,Paint pick s t 6 ∧ t 21=a+1 ∧ t 22=x ∧ t 23=h ∧
      ∀i,i<21 ∨ 23<i→t i=s i:=by
  let u:=WordAudit.Foreign.Weave.write s 23 h
  let v:=WordAudit.Foreign.Weave.write u 22 h
  let w:=WordAudit.Foreign.Weave.write v 22 (h+1)
  let y:=WordAudit.Foreign.Weave.write w 22 (h+2)
  let z:=WordAudit.Foreign.Weave.write y 22 x
  let t:=WordAudit.Foreign.Weave.write z 21 (a+1)
  have r:Paint (read 23 21) s u 1:=by unfold u;rw [←loc,←start];exact .act _ _
  have c:Paint (copy 22 23) u v 1:=.act _ _
  have p:Paint (inc 22) v w 1:=.act _ _
  have q:Paint (inc 22) w y 1:=.act _ _
  have f:Paint (read 22 22) y z 1:=by
    have k:y (h+2)=x:=by simp [y,w,v,u,WordAudit.Foreign.Weave.write,show h+2≠22 by omega,show h+2≠23 by omega,slot]
    unfold z;rw [←k];exact .act _ _
  have step:Paint (inc 21) z t 1:=by unfold t;rw [←start];exact .act _ _
  refine ⟨t,r.join (c.join (p.join (q.join (f.join step)))),rfl,rfl,rfl,?_⟩
  intro j g
  simp [t,z,y,w,v,u,WordAudit.Foreign.Weave.write,show j≠21 by omega,show j≠22 by omega,show j≠23 by omega]

structure Banked (H J:File b) : Prop where
  main:J.main=H.main
  aux:J.aux=H.aux
  keep:∀ r : Reg, r ≠ .old → r ≠ .inner → r ≠ .outer → J.env r = H.env r

theorem Banked.cfg (h:Banked H J) (c:Const H.env):Const J.env:=by
  refine ⟨?_,?_,c.space⟩
  · unfold atReg;rw [h.keep _ (by decide) (by decide) (by decide)];exact c.one
  unfold atReg;rw [h.keep _ (by decide) (by decide) (by decide)];exact c.neg

theorem Banked.num (h:Banked H J) (c:atReg H.env .terms N):atReg J.env .terms N:=by
  unfold atReg;rw [h.keep _ (by decide) (by decide) (by decide)];exact c

theorem Banked.trans {L:File b} (h:Banked H J) (g:Banked J L):Banked H L:=
  ⟨g.main.trans h.main,g.aux.trans h.aux,fun r p q l=>(g.keep r p q l).trans (h.keep r p q l)⟩

def single (pc:Nat):List Code:=emit pick pc++paintAxis (pc+6)
def cost (N:Nat):=costAt N+(Chrono.Tint.load atAxis+33)

structure Stroke (σ τ:State b f) (H J:File b) (h z n a:Nat):Prop where
  value:index τ h=z
  next:index τ 21=a+1
  frame:∀j,Small b j→(j<21∨24<j)→j≠h→index τ j=index σ j
  signed:Banked H J
  cap:Capped (index τ) (n+6)
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem singleRun (site:Lines b pc (single pc) prog)
    (start:index σ 21=a) (loc:index σ a=h) (lo:26<h) (slot:index σ (h+2)=x)
    (na:Names H.main top tip p rev) (inv:Source H.main top tip x i rev)
    (room:Small b (top+1)) (free:Small b (tip+1))
    (data:get H.main .gram 8 0 i=(z+1:Nat)) (key:z<N)
    (ready:atReg H.env .terms N) (c:Const H.env)
    (base:index σ 25=P) (tree:Tree P N σ)
    (below:h<P) (dim:4*N≤n) (cap:Capped (index σ) n) (sp:Small b (n+6)):
    ∃τ J q,Run C I prog (atPC σ H pc) (.step (atPC τ J (pc+26))) q ∧
      q≤cost N ∧ Stroke σ τ H J h z n a:=by
  obtain ⟨t,draw,adv,lbl,ptr,same⟩:=pickShape start loc lo slot
  unfold single at site
  obtain ⟨before,after⟩:=Consult.Track.Sweep.split site
  rw [span] at after
  obtain ⟨υ,j,walk,bill,eq,dat,out,limit⟩:=Restart.film (C:=C) (I:=I) (H:=H)
    before draw (c.space.down (by decide)) cap sp
  have rest (r:Nat) (fit:Small b r) (n:r<21∨23<r):index υ r=index σ r:=
    (eq _ fit).trans (same r n)
  have tree':Tree P N υ:=by
    have low:=tree.low
    refine ⟨tree.low,tree.room,?_,?_⟩
    · intro j m;exact (rest _ (tree.room.down (by omega)) (by omega)).trans (tree.node j m)
    intro j m;exact (rest _ (tree.room.down (by omega)) (by omega)).trans (tree.leaf j m)
  have xword:index υ 22=x:=(eq _ (c.space.down (by decide))).trans lbl
  have sword:index υ 23=h:=(eq _ (c.space.down (by decide))).trans ptr
  have keep:Source H.main top tip (index υ 22) i rev := xword.symm ▸ inv
  obtain ⟨τ,J,q,run,bound,f⟩:=axisRun (C:=C) (I:=I) after na keep room free data key sword (by omega) ready
    (sp.down (by omega)) c ((rest _ (c.space.down (by decide)) (by decide)).trans base) tree'
  refine ⟨τ,J,_,walk.append run,by unfold cost;omega,f.value,?_,?_,
    ⟨f.main,f.aux,fun r v w l=>f.env r v l w⟩,?_,f.data.trans dat,f.out.trans out⟩
  · exact (f.keep _ (c.space.down (by decide)) (by decide) (by omega)).trans
      ((eq _ (c.space.down (by decide))).trans adv)
  · intro j sj q ne
    exact (f.keep _ sj (by omega) ne).trans (rest _ sj (by omega))
  apply Restart.capped
  intro j sj
  by_cases eqj:j=h
  · rw [eqj,f.value];omega
  by_cases last:j=24
  · subst j
    rw [f.copied];omega
  rw [f.keep _ sj last eqj]
  exact limit j

#print axioms singleRun
end WordRAM.Native.Pane.AfterCut
