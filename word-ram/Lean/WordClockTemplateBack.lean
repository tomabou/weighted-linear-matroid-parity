import WordClockTemplateBase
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


variable {back pc₀ p q:Nat}
def toggle:=Plot.test 25 2 (inc 25) (clear 25 ⋈ₛ inc 22 ⋈ₛ inc 23)
def stepCursor:=copy 20 32 ⋈ₛ copy 21 33
def retire (pc back:Nat):List Code:=emit (toggle ⋈ₛ copy 25 25) back ++ (emit stepCursor (back+width toggle) ++ jump pc)
def land (back k:Nat):=if k=0 then back+width toggle else back
structure Pointers (s:Slots) (a b i:Nat): Prop where
  pos:s 22=a+i/2
  rank:s 23=b+i/2
  even:s 25=i%2
def safe (j:Nat):Prop:=j<20 ∨ j=24 ∨ 25<j

theorem turn (s:Slots) (zero₀:s 2=0) (p:Pointers s a d i):
    ∃t,Paint toggle s t 5 ∧ Pointers t a d (i+1) ∧ ∀j,safe j → t j=s j:=by
  obtain ⟨u,v,e⟩:=p
  by_cases h:s 25=0
  · refine ⟨_,(Paint.branch_yes (i:=25) (j:=2) (d':=clear 25 ⋈ₛ inc 22 ⋈ₛ inc 23)
        (by omega) (Paint.act s (.inc 25))).le (by decide),⟨?_,?_,?_⟩,?_⟩
    · change s 22=_;omega
    · change s 23=_;omega
    · change s 25+1=_;omega
    intro j kj;unfold safe at kj;simp [action,Foreign.Weave.target,write,show j≠25 by omega]
  have no:=Paint.branch_no (i:=25) (j:=2) (c':=inc 25) (by omega)
    ((Paint.act s (.zero 25)).join ((Paint.act _ (.inc 22)).join (Paint.act _ (.inc 23))))
  refine ⟨_,no,⟨?_,?_,?_⟩,?_⟩
  · change s 22+1=_;omega
  · change s 23+1=_;omega
  · change 0=_;omega
  intro j kj;unfold safe at kj
  simp [action,Foreign.Weave.target,write,show j≠25 by omega,show j≠22 by omega,show j≠23 by omega]

theorem sweep (L:Lines b back (retire pc back) prog)
    (beginAt:σ.pc.val=land back k) (k₁:k≤1)
    (zero₀:index σ 2=0) (ptr:Pointers (index σ) a d i)
    (start:index σ 32=p) (endAt:index σ 33=q)
    (sm:Small b 33) (bound:Capped (index σ) n) (room:Small b (n+8)) (dst:Small b pc):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤9 ∧ τ.pc.val=pc ∧
       Pointers (index τ) a d (i+k) ∧ index τ 20=p ∧ index τ 21=q ∧
       (∀j,Small b j → safe j → index τ j=index σ j) ∧ τ.data=σ.data ∧ τ.out=σ.out:=by
  unfold retire at L
  obtain ⟨turnPC,L⟩:=Foreign.Notify.segments L
  rw [span,width] at L
  rw [emit] at turnPC
  obtain ⟨turnPC,nopPC⟩:=Foreign.Notify.segments turnPC
  rw [span] at nopPC
  obtain ⟨stepPC,backPC⟩:=Foreign.Notify.segments L
  rw [span] at backPC
  have noOp (s:Slots) (cap:Capped s (n+5)):
      Printed C I H prog σ s s (back+width toggle) (back+(width toggle+1)) 1:=by
    have id:action s (.mov (.reg 25) (.reg 25))=s:=by
      funext j;by_cases h:j=25<;> simp [action,Foreign.Weave.target,port,result,write,h]
    have e:Draw (copy 25 25) s s 1:=by
      have h:=Draw.op s (.mov (.reg 25) (.reg 25));rw [id] at h;exact h
    exact e.compile nopPC (sm.down (by decide)) cap (room.down (by omega))
  have advance : ∃u j,Printed C I H prog σ (index σ) u (land back k) (back+(width toggle+1)) j ∧
      j≤6 ∧ Capped u (n+5) ∧ Pointers u a d (i+k) ∧
      ∀l,safe l → u l=index σ l:=by
    by_cases eq:k=0
    · rw [eq];have cap:Capped (index σ) (n+5):=fun i=>Nat.le_trans (bound i) (by omega)
      exact ⟨_,1,noOp _ cap,by decide,cap,ptr,fun _ _=>rfl⟩
    rw [show k=1 by omega]
    obtain ⟨u,⟨j,t,e⟩,w,r⟩:=turn (index σ) zero₀ ptr
    have cap:Capped u (n+5):=fun l=>Nat.le_trans (t.boundary bound l) (by omega)
    exact ⟨u,_,(t.compile turnPC (sm.down (by decide)) bound (room.down (by omega))).append
      (noOp _ cap),by omega,cap,w,r⟩
  obtain ⟨u,j,t,h,z,q₀,r⟩:=advance
  let v:=write (write u 20 (u 32)) 21 (u 33)
  have step:Draw stepCursor u v 2:=.join (.op _ _) (.op _ _)
  have go:=step.compile (C:=C) (I:=I) (H:=H) (σ:=σ) stepPC (sm.down (by decide)) z
    (room.down (by omega))
  unfold Printed at t; rw [reset beginAt] at t
  have eq (l:Nat) (sl:Small b l):index (view σ v pc) l=v l:=
    index_at sl (room.down (Nat.le_trans (step.boundary z l) (by omega)))
  refine ⟨_,_,(t.append go).append (move backPC),by omega,pc_val dst,⟨?_,?_,?_⟩,?_,?_,?_,rfl,rfl⟩
  · exact (eq 22 (sm.down (by decide))).trans q₀.pos
  · exact (eq 23 (sm.down (by decide))).trans q₀.rank
  · exact (eq 25 (sm.down (by decide))).trans q₀.even
  · exact (eq 20 (sm.down (by decide))).trans ((r 32 (by unfold safe;decide)).trans start)
  · exact (eq 21 (sm.down (by decide))).trans ((r 33 (by unfold safe;decide)).trans endAt)
  intro l sl g
  rw [eq l sl,←r l g]
  unfold safe at g
  simp [v,write,show l≠21 by omega,show l≠20 by omega]
#print axioms sweep
end WordAudit.Clock.Template
