import WordFieldDeckDye
namespace WordRAM.Native.Low32.Deck
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Ingest (bit)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6900
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b m n d t q i k r j N a z l e y x : Nat} {ρ : Env b} {h old out : Mem b}
open Ordinary
open WordBootAuxCPU (atPC inst jumpAt)
open WordBootGate (captureAt save ownEnv)
open Probe (index Lines)
open Pane (Directory key address)
variable {f D pc : Nat} {C : Codec F f} {I : InputROM b f}
  {σ τ υ : State b f} {H U Y : File b} {prog : List Code}
  {X : RollCode.Tape F} {name : Nat→Nat} {s : Frontline F P}
  {op:Code} {src dst:Adr}

structure Width (b a d x y z N:Nat):Prop where
  low:27≤a
  high:a+3≤d
  gap:d+2≤y
  hfit:Small b (y+1)
  alias:Small b (x+1)
  size:Small b (N+1)
  name:z<N

structure Cursor (σ:State b f) (a d x y z N:Nat):Prop where
  hdr:index σ 17=a
  slot:index σ 18=d
  count:index σ 19=N
  tag:index σ 20=x
  backup:index σ 21=y
  here:index σ 22=z
  zero:index σ 26=0

structure Still (H U:File b):Prop where
  main:U.main=H.main
  aux:U.aux=H.aux
  regs:∀u,u≠.old→U.env u=H.env u

theorem Still.refl (H:File b):Still H H:=⟨rfl,rfl,fun _ _=>rfl⟩
theorem Still.const (g:Still H U) (c:Const H.env):Const U.env:=
  ⟨by unfold atReg;rw [g.regs _ (by decide)];exact c.one,by unfold atReg;rw [g.regs _ (by decide)];exact c.neg,c.space⟩
theorem Still.cat (g:Still H U) (h:Still U Y):Still H Y:=
  ⟨h.main.trans g.main,h.aux.trans g.aux,fun _ e=>(h.regs _ e).trans (g.regs _ e)⟩

def away (j:Nat):Prop:=j<17 ∨ 26<j

structure Prefix (σ τ:State b f) (z:Nat):Prop where
  data:τ.data=σ.data
  output:τ.out=σ.out
  same:∀j,Small b j→j≠23→j≠24→index τ j=index σ j
  here:index τ 23=z+1
  tail:index τ 24=z+2

theorem enter (L:Lines b pc (code pc) prog) (w:Width b a d x y z N) (p:Cursor σ a d x y z N):
    ∃τ,Go C I prog pc 2 5 σ τ H H 3 ∧ Prefix σ τ a ∧ Cursor τ a d x y z N:=by
  obtain ⟨lo,hi,gap,cap,_,_,lt⟩:=w
  have c:=test (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=2) (t:=28) (dst:=.reg 19) (src:=.reg 22)
    L ⟨by decide,rfl⟩ p.count p.here
  rw [ite_eq_right (Nat.not_le.mpr lt)] at c
  have e:=inc (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=3) (dst:=.reg 23) (src:=.reg 17) (j:=23)
    L ⟨by decide,rfl⟩ rfl p.hdr
  have q:index (wr σ 23 (a+1)) 23=a+1:=by rw [read (cap.down (by omega)) (cap.down (by omega))
    (cap.down (by omega)),ite_eq_left rfl]
  have g:=inc (C:=C) (I:=I) (H:=H) (a:=4) (dst:=.reg 24) (src:=.reg 23) (j:=24)
    L ⟨by decide,rfl⟩ rfl q
  let τ:=wr (wr σ 23 (a+1)) 24 (a+2)
  have eq (j:Nat) (sj:Small b j) : index τ j=
      if j=24 then a+2 else if j=23 then a+1 else index σ j:=by
    unfold τ
    rw [read (cap.down (by omega)) (cap.down (by omega)) sj,read (cap.down (by omega)) (cap.down (by omega)) sj]
  have keep (j:Nat) (hj:j≤26) (r:j≠23) (s:j≠24):index τ j=index σ j:=by
    rw [eq _ (cap.down (by omega)),ite_eq_right s,ite_eq_right r]
  refine ⟨τ,(c.cat e).cat g,⟨rfl,rfl,?_,?_,?_⟩,?_⟩
  · intro j sj m n;rw [eq j sj,ite_eq_right n,ite_eq_right m]
  · rw [eq _ (cap.down (by omega)),ite_eq_right (by decide),ite_eq_left rfl]
  · rw [eq _ (cap.down (by omega)),ite_eq_left rfl]
  constructor <;>rw [keep _ (by decide) (by decide) (by decide)]
  all_goals first | exact p.hdr | exact p.slot | exact p.count | exact p.tag | exact p.backup | exact p.here | exact p.zero

structure Paint (σ τ:State b f) (a d y v:Nat):Prop where
  data:τ.data=σ.data
  output:τ.out=σ.out
  moved:index τ (a+1)=v
  next:index τ (a+2)=d
  backup:index τ y=index σ (a+1)
  same:∀j,Small b j→j≠25→j≠a+1→j≠a+2→j≠y→index τ j=index σ j

theorem paint (L:Lines b pc (code pc) prog) (w:Width b a d x y z N) (p:Cursor σ a d x y z N)
    (h:index σ 23=a+1) (tail:index σ 24=a+2)
    (cfg:Const H.env) (colors:Colors H.main s i z) (live:index σ (a+2)=z)
    (row:index σ (a+1)=0↔i∈s.desk.shelf.rows):
    ∃τ U q,Go C I prog pc 5 19 σ τ H U q ∧ q≤212 ∧ Still H U ∧
      Paint σ τ a d y (flag s i) ∧ Cursor τ a d x y z N ∧ index τ 24=a+2:=by
  obtain ⟨lo,hi,gap,cap,_,size,lt⟩:=w
  have c:=test (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=5) (t:=19) (dst:=.reg 19) (src:=.ptr 24)
    L ⟨by decide,rfl⟩ p.count ((deref tail).trans live)
  rw [ite_eq_right (Nat.not_le.mpr lt)] at c
  let u:=index σ (a+1)
  have us:Small b u:=(σ.ix (idx b (a+1))).isLt
  let A:=wr σ 25 u
  let B:=wr A y u
  let E:=wr B (a+2) d
  let U:=save H .old z
  have w1 (j:Nat) (sj:Small b j):index A j=if j=25 then u else index σ j:=read (cap.down (by omega)) us sj
  have w2 (j:Nat) (sj:Small b j):index B j=if j=y then u else index A j:=read (cap.down (by omega)) us sj
  have w3 (j:Nat) (sj:Small b j):index E j=if j=a+2 then d else index B j:=read (cap.down (by omega)) (cap.down (by omega)) sj
  have keep (j:Nat) (sj:Small b j) (m:j≠25) (n:j≠y) (r:j≠a+2):index E j=index σ j:=by
    rw [w3 j sj,ite_eq_right r,w2 j sj,ite_eq_right n,w1 j sj,ite_eq_right m]
  have u1:index A 21=y:=by rw [w1 _ (cap.down (by omega)),ite_eq_right (by decide),p.backup]
  have u2:index A 25=u:=by rw [w1 _ (cap.down (by omega)),ite_eq_left rfl]
  have u3:index B 24=a+2:=by
    rw [w2 _ (cap.down (by omega)),ite_eq_right (by omega),w1 _ (cap.down (by omega)),ite_eq_right (by decide),tail]
  have u4:index B 18=d:=by
    rw [w2 _ (cap.down (by omega)),ite_eq_right (by omega),w1 _ (cap.down (by omega)),ite_eq_right (by decide),p.slot]
  have u5:index E 22=z:=(keep _ (cap.down (by omega)) (by decide) (by omega) (by omega)).trans p.here
  have u6:index E 23=a+1:=(keep _ (cap.down (by omega)) (by decide) (by omega) (by omega)).trans h
  have u7:index E 25=0↔i∈s.desk.shelf.rows:=by
    rw [w3 _ (cap.down (by omega)),ite_eq_right (by omega),w2 _ (cap.down (by omega)),
      ite_eq_right (by omega),u2];exact row
  have u8:index E 26=0:=(keep _ (cap.down (by omega)) (by decide) (by omega) (by omega)).trans p.zero
  have a1:Go C I prog pc 6 7 σ A H H 1:=move (dst:=.reg 25) (src:=.ptr 23) (j:=25) L ⟨by decide,rfl⟩ rfl (deref h)
  have a2:Go C I prog pc 7 8 A B H H 1:=move (dst:=.ptr 21) (src:=.reg 25) L ⟨by decide,rfl⟩ (ptr u1) u2
  have a3:Go C I prog pc 8 9 B E H H 1:=move (dst:=.ptr 24) (src:=.reg 18) L ⟨by decide,rfl⟩ (ptr u3) u4
  have a4:Go C I prog pc 9 10 E E H U 3:=by
    have d:Slot pc 9 (.capture .old (.reg 22)):=⟨by decide,rfl⟩
    have b:=captureAt (C:=C) (I:=I) (σ:=E) (H:=H) (sz L d) (entry L d)
    change labelAt E (.reg 22)=z at u5;rw [u5] at b;exact .one b
  have same:Still H U:=⟨rfl,rfl,fun _ ne=>by simp [U,save,bind,ne]⟩
  have readU:atReg U.env .old z:=ownEnv H .old (nat_fits (size.down (by omega)))
  obtain ⟨q,g,charge⟩:=dye (C:=C) (I:=I) L (by omega) (cap.down (by omega)) u6 u7 u8 (same.const cfg) readU colors
  have sf:Small b (flag s i):=cfg.space.down (by unfold flag;split <;>(repeat split) <;>decide)
  let τ:=wr E (a+1) (flag s i)
  have v (j:Nat) (sj:Small b j):index τ j=if j=a+1 then flag s i else index E j:=read (cap.down (by omega)) sf sj
  have ok (j:Nat) (sj:Small b j) (m:j≠25) (r:j≠a+1) (s:j≠a+2) (t:j≠y):index τ j=index σ j:=by
    rw [v j sj,ite_eq_right r,keep j sj m t s]
  have eq (j:Nat) (hj:j≤26) (m:j≠25):index τ j=index σ j:=ok _ (cap.down (by omega)) m (by omega) (by omega) (by omega)
  refine ⟨τ,U,_,((((c.cat a1).cat a2).cat a3).cat a4).cat g,by omega, same,
    ⟨rfl,rfl,?_,?_,?_,ok⟩,?_,(eq 24 (by decide) (by decide)).trans tail⟩
  · rw [v _ (cap.down (by omega)),ite_eq_left rfl]
  · rw [v _ (cap.down (by omega)),ite_eq_right (by omega),w3 _ (cap.down (by omega)),ite_eq_left rfl]
  · rw [v _ (cap.down (by omega)),ite_eq_right (by omega),w3 _ (cap.down (by omega)),ite_eq_right (by omega),
      w2 _ (cap.down (by omega)),ite_eq_left rfl]
  constructor <;>rw [eq _ (by decide) (by decide)]
  all_goals first | exact p.hdr | exact p.slot | exact p.count | exact p.tag | exact p.backup | exact p.here | exact p.zero

#print axioms enter
#print axioms paint
end WordRAM.Native.Low32.Deck
