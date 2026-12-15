import WordAfterCutShift
namespace WordRAM.Native.Pane.AfterCut.Roll
open WordRAM WordRAM.Native Ordinary Low32
open WordRAM.Native.Probe (index Lines)
open WordBootAuxCPU (atPC)
open WordBootGate (save ownEnv)
open WordWide (lit)
open _root_.WordRAM.Native.Low32.Chrono.Tint (Reads load)
set_option maxRecDepth 8500
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc h i z N P fee top x tip p :Nat}
  {C:Codec F f} {I:InputROM b f} {σ τ:State b f} {H J:File b} {prog:List Code}
  {ρ:Env b} {s:Mem b}

open WordAudit.Foreign.Weave
open _root_.WordRAM.Native.Low32.Flat.Trie (costAt)
variable {K a n:Nat} {rev:Bool}
def paintAxis (pc:Nat):List Code:= [.capture .old (.reg 22)]++paintIf (pc+1) (addressBlock atAxis)

theorem axisRun (site:Lines b pc (paintAxis pc) prog)
    (a:Names H.main top tip p rev) (inv:Source H.main top tip (index σ 22) i rev)
    (room:Small b (top+1)) (free:Small b (tip+1))
    (data:get H.main .gram 8 0 i=(z+1:Nat)) (key:z<K+N) (old:z<K→index σ h=z) (eligible:index σ 17=K) (fit:Small b z) (dst:index σ 23=h) (low:25<h)
    (ready:atReg H.env .terms N) (wide:Small b (4*N)) (c:Const H.env)
    (base:index σ 25=P) (tree:WordRAM.Native.Low32.Flat.Trie.Band.Tree P N K σ) :
    ∃τ J q,Run C I prog (atPC σ H pc) (.step (atPC τ J (pc+23))) q ∧
      q≤WordRAM.Native.Low32.Flat.Trie.costAt N+(load atAxis+47) ∧ Updated σ τ H J h z:=by
  have cap:Small b (pc+23):=site.cap
  unfold paintAxis at site
  obtain ⟨before,last⟩:=Consult.Track.Sweep.split site
  let A:=save H .old (index σ 22)
  have e:=WordBootGate.captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.old) (a:=.reg 22)
    (cap.down (show pc≤pc+23 by omega)) (before.line 0 (by decide))
  have cfg:Const A.env:=⟨by simpa [A,atReg,save,WordRAM.bind] using c.one,
    by simpa [A,atReg,save,WordRAM.bind] using c.neg,c.space⟩
  have terms:atReg A.env .terms N:=by simpa [A,atReg,save,WordRAM.bind] using ready
  have address:atReg A.env .old (index σ 22):=ownEnv H .old (WordBootGate.captured σ (.reg 22))
  obtain ⟨r,got,cost⟩:=decodeAxis cfg address a inv room free
  have go:=readBlock cfg got data fit
  obtain ⟨τ,J,k,run,fee,hold⟩:=paintIfAt (C:=C) (I:=I) (σ:=σ) (H:=A) last go key old eligible dst low terms wide cfg base tree
  refine ⟨τ,J,_,Run.more e run,by omega,⟨hold.ptr,hold.value,hold.copied,hold.keep,hold.main,hold.aux,?_,hold.data,hold.out⟩⟩
  intro r l m n
  exact (hold.env _ l m n).trans (by simp [A,save,WordRAM.bind,l])

def single (pc:Nat):List Code:=emit pick pc++paintAxis (pc+6)
def cost (N:Nat):=costAt N+(Chrono.Tint.load atAxis+53)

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
    (data:get H.main .gram 8 0 i=(z+1:Nat)) (key:z<K+N) (old:z<K→index σ h=z) (eligible:index σ 17=K) (fit:K+N≤n)
    (ready:atReg H.env .terms N) (c:Const H.env)
    (base:index σ 25=P) (tree:Flat.Trie.Band.Tree P N K σ)
    (below:h<P) (dim:4*N≤n) (cap:Capped (index σ) n) (sp:Small b (n+6)):
    ∃τ J q,Run C I prog (atPC σ H pc) (.step (atPC τ J (pc+29))) q ∧
      q≤cost N ∧ Stroke σ τ H J h z n a:=by
  obtain ⟨t,draw,adv,lbl,ptr,same⟩:=pickShape start loc lo slot
  unfold single at site
  obtain ⟨before,after⟩:=Consult.Track.Sweep.split site
  rw [span] at after
  obtain ⟨υ,j,walk,bill,eq,dat,out,limit⟩:=Restart.film (C:=C) (I:=I) (H:=H)
    before draw (c.space.down (by decide)) cap sp
  have rest (r:Nat) (fit:Small b r) (n:r<21∨23<r):index υ r=index σ r:=
    (eq _ fit).trans (same r n)
  have tree':Flat.Trie.Band.Tree P N K υ:=by
    have low:=tree.low
    refine ⟨tree.low,tree.room,?_,?_⟩
    · intro j m;exact (rest _ (tree.room.down (by omega)) (by omega)).trans (tree.node j m)
    intro j m;exact (rest _ (tree.room.down (by omega)) (by omega)).trans (tree.leaf j m)
  have xword:index υ 22=x:=(eq _ (c.space.down (by decide))).trans lbl
  have sword:index υ 23=h:=(eq _ (c.space.down (by decide))).trans ptr
  have keep:Source H.main top tip (index υ 22) i rev := xword.symm ▸ inv
  obtain ⟨τ,J,q,run,bound,f⟩:=axisRun (C:=C) (I:=I) after na keep room free data key
    (fun g=>(rest _ (sword ▸ (υ.ix (idx b 23)).isLt) (by omega)).trans (old g))
    ((rest _ (c.space.down (by decide)) (by decide)).trans eligible) (sp.down (by omega)) sword (by omega) ready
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
    rcases f.copied with q|q
    · rw [q];omega
    rw [q];exact limit _
  rw [f.keep _ sj last eqj]
  exact limit j

#print axioms singleRun
end WordRAM.Native.Pane.AfterCut.Roll
