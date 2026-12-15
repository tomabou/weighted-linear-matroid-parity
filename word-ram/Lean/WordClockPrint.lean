import WordClockBurst
namespace WordRAM.FieldCPU.Repair.Reseat.Burst
open Ordinary Native ParityCode ParityMachine Native.Probe
set_option maxHeartbeats 500000
set_option maxRecDepth 1800
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc p q stop dst dest source:Nat}
    {C:Codec F f} {I:InputROM b f} {prog pre: List Code} {σ τ:State b f} {H:File b} {src:List Adr}

variable {nextPc i:Nat}

def front (stop:Nat):List Code:=[
  .ordinary (.inc (.reg 15) (.reg 7)),.ordinary (.inc (.reg 10) (.reg 20)),
  .ordinary (.mov (.reg 13) (.reg 21)),.ordinary (.jump stop)]

def leaf : List Adr := [.reg 10,.reg 11,.ptr 15,.reg 12,.reg 13]
def payload : List Adr := [.reg 14,.ptr 7,.reg 6,.reg 4,.reg 5]
def emptyLeaf : List Adr := [.reg 2,.reg 2,.reg 2,.reg 12,.reg 2]
def branch : List Adr := [.reg 16,.reg 17,.reg 18,.reg 12]

theorem first (L:Lines b pc (front stop) prog) (pos:σ.pc.val=pc)
    (lp:27≤p) (lq:p+5≤q) (nd:q+5≤dest)
    (sd:Small b (dest+1)) (low:Small b stop)
    (r20:index σ 20=p) (r21:index σ 21=q) (r7:index σ 7=dest):
    ∃τ, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 4 ∧ τ.pc.val=stop ∧
      index τ 10=p+1 ∧ index τ 13=q ∧ index τ 15=dest+1 ∧
      (∀i,Small b i→i≠10→i≠13→i≠15→index τ i=index σ i) ∧ τ.data=σ.data ∧ τ.out=σ.out:=by
  have small:Small b (pc+4):=L.cap
  let u:=Probe.set σ 15 (dest+1)
  let v:=Probe.set u 10 (p+1)
  let w:=Probe.set v 13 q
  have p₁:u.pc.val=pc+1:=setpc pos (small.down (by omega))
  have p₂:v.pc.val=pc+2:=setpc p₁ (small.down (by omega))
  have p₃:w.pc.val=pc+3:=setpc p₂ (small.down (by omega))
  have eu (i) (sm:Small b i) (n:i≠15):index u i=index σ i:=set_index sm (sd.down (by omega)) n
  have ev (i) (sm:Small b i) (n:i≠10):index v i=index u i:=set_index sm (sd.down (by omega)) n
  have ew (i) (sm:Small b i) (n:i≠13):index w i=index v i:=set_index sm (sd.down (by omega)) n
  have t1:dispatch C I.data σ (.inc (.reg 15) (.reg 7))=.step u:=by
    change Next.step (Probe.set σ 15 (index σ 7+1))=_
    rw [r7]
  have t2:dispatch C I.data u (.inc (.reg 10) (.reg 20))=.step v:=by
    change Next.step (Probe.set u 10 (index u 20+1))=_
    rw [eu _ (sd.down (by omega)) (by decide),r20]
  have t3:dispatch C I.data v (.mov (.reg 13) (.reg 21))=.step w:=by
    change Next.step (Probe.set v 13 (index v 21))=_
    rw [ev _ (sd.down (by omega)) (by decide),eu _ (sd.down (by omega)) (by decide),r21]
  have run:Run C I prog ⟨σ,H⟩ (.step ⟨go w stop,H⟩) 4:=
    .more (L.issue (i:=0) (show 0<4 by decide) pos rfl t1)
      (.more (L.issue (i:=1) (show 1<4 by decide) p₁ rfl t2)
      (.more (L.issue (i:=2) (show 2<4 by decide) p₂ rfl t3)
        (.one (L.issue (i:=3) (op:=.jump stop) (show 3<4 by decide) p₃ rfl rfl))))
  exact ⟨_,run,idx_eq low,(ew _ (sd.down (by omega)) (by decide)).trans (set_ok (sd.down (by omega))),
    set_ok (sd.down (by omega)),(ew _ (sd.down (by omega)) (by decide)).trans
    ((ev _ (sd.down (by omega)) (by decide)).trans (set_ok sd)),
    fun i h a b c=>(ew _ h b).trans ((ev _ h a).trans (eu _ h c)),rfl,rfl⟩

structure Live (σ τ:State b f) (p q dest:Nat) : Prop where
  leaf:∀i k,[p+1,index σ 11,index σ (dest+1),index σ 12,q][i]?=some k→index τ (p+i)=k
  payload:∀i k,[index σ 14,index σ dest,index σ 6,index σ 4,index σ 5][i]?=some k→index τ (q+i)=k
  next:index τ 20=p+5
  next₂:index τ 21=q+5
  keep:∀i,Small b i→i≠10→i≠13→i≠15→i≠20→i≠21→(i<p ∨ p+5≤i)→(i<q ∨ q+5≤i)→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

variable {fromPc:Nat}

theorem assemble (L:Lines b pc (front fromPc) prog)
    (L₁:Lines b fromPc (code 20 nextPc leaf) prog) (L₂:Lines b nextPc (code 21 stop payload) prog)
    (pos:σ.pc.val=pc) (lp:27≤p) (lq:p+5≤q) (nd:q+5≤dest)
    (sd:Small b (dest+1)) (low:Small b stop)
    (r20:index σ 20=p) (r21:index σ 21=q) (r7:index σ 7=dest):
    ∃τ,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 26 ∧ τ.pc.val=stop ∧ Live σ τ p q dest:=by
  have small:Small b fromPc:=L₁.cap.down (Nat.le_add_right _ _)
  have mid:Small b nextPc:=L₂.cap.down (Nat.le_add_right _ _)
  obtain ⟨u,a,p₁,u10,u13,u15,stay,dat,out⟩:=first (C:=C) (I:=I) (H:=H)
    L pos lp lq nd sd small r20 r21 r7
  have u20:index u 20=p:=(stay _ (sd.down (by omega)) (by decide) (by decide) (by decide)).trans r20
  have u21:index u 21=q:=(stay _ (sd.down (by omega)) (by decide) (by decide) (by decide)).trans r21
  have sm:Small b (p+5):=sd.down (by omega)
  have ok:∀a∈leaf,free u 20 (p+leaf.length) a:=by
    simp only [leaf,List.mem_cons,List.not_mem_nil,or_false]
    intro r m
    rcases m with rfl|rfl|rfl|rfl|rfl
    · simp [free]
    · simp [free]
    · simp only [free,u15,List.length_cons,List.length_nil];exact ⟨by decide,by omega,sd⟩
    · simp [free]
    · simp [free]
  obtain ⟨v,c,p₂,e₁⟩:=script (C:=C) (I:=I) (H:=H) L₁ p₁ mid u20 (by omega) sm ok
  have words:leaf.map (val u)=[p+1,index σ 11,index σ (dest+1),index σ 12,q]:=by
    simp only [leaf,List.map_cons,List.map_nil,val,u10,u13,u15]
    rw [stay 11 (sd.down (by omega)) (by decide) (by decide) (by decide),
      stay 12 (sd.down (by omega)) (by decide) (by decide) (by decide),
      stay (dest+1) sd (by omega) (by omega) (by omega)]
  rw [words] at e₁
  have v21:index v 21=q:=(e₁.keep 21 (sd.down (by omega)) (by decide) (.inl (by omega))).trans u21
  have firstHalf (i:Nat) (fit:Small b i) (z:i≠10) (y:i≠13) (x:i≠15) (w:i≠20)
      (low:i<p ∨ p+5≤i):index v i=index σ i:=
    (e₁.keep i fit w low).trans (stay i fit z y x)
  have v7:index v 7=dest:=(firstHalf 7 (sd.down (by omega)) (by decide) (by decide) (by decide)
      (by decide) (.inl (by omega))).trans r7
  have ok₂:∀a∈payload,free v 21 (q+payload.length) a:=by
    simp only [payload,List.mem_cons,List.not_mem_nil,or_false]
    intro r m
    rcases m with rfl|rfl|rfl|rfl|rfl
    · simp [free]
    · simp only [free,v7,List.length_cons,List.length_nil]
      exact ⟨by decide,nd,sd.down (by omega)⟩
    · simp [free]
    · simp [free]
    · simp [free]
  obtain ⟨τ,d,p₃,e₂⟩:=script (C:=C) (I:=I) (H:=H) L₂ p₂ low v21 (by omega)
    (show Small b (q+5) from sd.down (by omega)) ok₂
  have words₂:payload.map (val v)=[index σ 14,index σ dest,index σ 6,index σ 4,index σ 5]:=by
    simp only [payload,List.map_cons,List.map_nil,val,v7]
    rw [firstHalf 14 (sd.down (by omega)) (by decide) (by decide) (by decide) (by decide) (.inl (by omega)),
      firstHalf dest (sd.down (by omega)) (by omega) (by omega) (by omega) (by omega) (.inr (by omega)),
      firstHalf 6 (sd.down (by omega)) (by decide) (by decide) (by decide) (by decide) (.inl (by omega)),
      firstHalf 4 (sd.down (by omega)) (by decide) (by decide) (by decide) (by decide) (.inl (by omega)),
      firstHalf 5 (sd.down (by omega)) (by decide) (by decide) (by decide) (by decide) (.inl (by omega))]
  rw [words₂] at e₂
  refine ⟨τ,(a.append c).append d,p₃,⟨?_,e₂.words,?_,e₂.ptr,?_,
    e₂.data.trans (e₁.data.trans dat),e₂.out.trans (e₁.out.trans out)⟩⟩
  · intro i k h
    obtain ⟨bound,_⟩:=List.getElem?_eq_some_iff.mp h
    change i<5 at bound
    exact (e₂.keep _ (sd.down (by omega)) (by omega) (.inl (by omega))).trans (e₁.words _ _ h)
  · exact (e₂.keep _ (sd.down (by omega)) (by decide) (.inl (by omega))).trans e₁.ptr
  intro i sm z y x w l g j
  exact (e₂.keep _ sm l j).trans (firstHalf _ sm z y x w g)

#print axioms assemble
end WordRAM.FieldCPU.Repair.Reseat.Burst
