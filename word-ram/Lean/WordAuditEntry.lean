import WordAuditStamped
import WordAuditHand
namespace WordRAM.Native.Low32.Flat.Switch
open WordWide (lit)
open Ordinary Lean.Grind Freeze
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f i n d r j k l:Nat}
  {C:Codec F f} {I:InputROM b f} {σ:State b f} {code:List Code} {h old a y:Mem b} {ρ:Env b}
open Probe (Lines)
variable {pc q cost:Nat} {S U V:File b}

open Shuttle (link Ready)
def bud := Expr.test (.load .gram (lit 7) (.reg .dig) (link 0)) (link 0) (link 1)
def block := Expr.load .gram (lit 8) .zero (.add bud (.reg .scale))
def gate := Expr.load .gram (lit 8) (lit 19) block
def entry := Expr.load .gram (lit 8) (lit 13) gate

def Evidence (h:Mem b) (d x:Nat) :=
  ∃i j v w:Nat,Small b (i+1) ∧ Small b (j+1) ∧ get h .gram 2 d 0=i+1 ∧ get h .gram 2 d 1=j+1 ∧
    get h .gram 8 0 (if get h .gram 7 d (i+1)=0 then i else j)=v ∧
    get h .gram 8 19 v=w ∧ get h .gram 8 13 w=x

theorem resolve (c:Ready ρ d n) (p:Evidence h d k) :
    ∃cost,Eval h ρ entry k cost ∧ cost≤162:=by
  obtain ⟨i,j,v₀,w,si,sj,first,last,source,line,done⟩:=p
  have l:Eval h ρ (link 0) (i+1:Nat) 8:=by
    rw [Int.natCast_add,Int.natCast_one,←first]
    exact .load (c.literal 2 (by decide)) (var_read c.child) zero_read
  have r:Eval h ρ (link 1) (j+1:Nat) 10:=by
    rw [Int.natCast_add,Int.natCast_one,←last]
    exact .load (c.literal 2 (by decide)) (var_read c.child) (c.literal 1 (by decide))
  have b':=Eval.load (a:=.gram) (c.literal 7 (by decide)) (var_read c.child) l
  let m:=if get h .gram 7 d (i+1)=0 then i else j
  have value:∃q,Eval h ρ bud (m+1:Nat) q ∧ q≤36:=by
    unfold m
    split
    next eq=>rw [eq] at b';exact ⟨_,.yes b' l,by decide⟩
    next eq=>exact ⟨_,.no b' eq r,by decide⟩
  obtain ⟨q,v,bound⟩:=value
  have fit:Small b m:=by unfold m;split <;> unfold Small at * <;> omega
  have code:=Eval.add v (var_read c.neg) (by
    rw [show ((m+1:Nat):Int) + -1=m by omega];exact nat_fits fit)
  rw [show ((m+1:Nat):Int) + -1=m by omega] at code
  have get₁:=Eval.load (a:=.gram) (c.literal 8 (by decide)) zero_read code
  change get h .gram 8 0 m=v₀ at source
  rw [source] at get₁
  have get₂:=Eval.load (a:=.gram) (c.literal 8 (by decide)) (c.literal 19 (by decide)) get₁
  rw [line] at get₂
  have lookup:=Eval.load (a:=.gram) (c.literal 8 (by decide)) (c.literal 13 (by decide)) get₂
  rw [done] at lookup
  exact ⟨_,lookup,by omega⟩


def locate:List Code:=[.lit .labels 1,.lit .scale (-1),.capture .dig (.reg 14),
    .lit .width 0,.compute false .ti entry]
def preface (pc:Nat):=locate ++ unpack (pc+5)

theorem signal (A:Lines b pc locate code) (ptr:Probe.index σ 14=d)
    (small:Small b 66) (key:Evidence S.main d k) :
    ∃Y q,passage C I σ code pc 0 5 S Y q ∧ Y.main=S.main ∧ Y.aux=S.aux ∧
       atReg Y.env .ti k ∧ atReg Y.env .scale (-1) ∧ q≤170:=by
  let Y1:=Freeze.setReg S .labels 1
  have a0:passage C I σ code pc 0 1 S Y1 1:=
    Shuttle.pass (op:=.lit .labels 1) A ⟨by decide,rfl⟩ (Do.lit _ (show Fits b 1 from small.down (by decide:1≤66)))
  let Y2:=Freeze.setReg Y1 .scale (-1)
  have a1:passage C I σ code pc 1 2 Y1 Y2 1:=
    Shuttle.pass (op:=.lit .scale (-1)) A ⟨by decide,rfl⟩ (Do.lit _ (show Fits b (-1) from small.down (by decide:1≤66)))
  let Y3:=Freeze.setReg Y2 .dig d
  have a2:passage C I σ code pc 2 3 Y2 Y3 3:=
    Shuttle.grab (reg:=.dig) A ⟨by decide,rfl⟩ ptr
  let Y4:=Freeze.setReg Y3 .width 0
  have a3:passage C I σ code pc 3 4 Y3 Y4 1:=
    Shuttle.pass (op:=.lit .width 0) A ⟨by decide,rfl⟩ (Do.lit _ (show Fits b 0 from small.down (by decide:0≤66)))
  have cnt:atReg Y1.env .labels (1:Nat):=one_bound (small.down (by decide))
  have neg:atReg Y2.env .scale (-1):=by
    have f:Fits b (-1):=small.down (by decide:1≤66)
    simp [Y2,Freeze.setReg,WordRAM.bind,atReg,decode f]
  have head:atReg Y3.env .dig d:=one_bound (ptr ▸ (σ.ix (idx b 14)).isLt)
  have ready:Shuttle.Ready Y4.env d 0:=⟨⟨cnt,neg,small⟩,head,one_bound small_zero⟩
  obtain ⟨q,read,fee⟩:=resolve ready key
  let Y5:=Freeze.setReg Y4 .ti k
  have a4:passage C I σ code pc 4 5 Y4 Y5 (q+2):=
    Shuttle.pass (op:=.compute false .ti entry) A ⟨by decide,rfl⟩ (Do.compute read read.fits)
  have r4:atReg Y5.env .ti k:=one_bound (show Small b k from read.fits)
  exact ⟨Y5,_,(((a0.andThen a1).andThen a2).andThen a3).andThen a4,rfl,rfl,r4,neg,by omega⟩


theorem load (A:Lines b pc (preface pc) code) (ptr:Probe.index σ 14=d)
    (small:Small b 66) (key:Evidence S.main d k) (atPc:σ.pc.val=pc) :
    ∃τ Y q,Run C I code ⟨σ,S⟩ (.step ⟨τ,Y⟩) q ∧
      τ.pc.val=pc+10 ∧ Fixed σ τ ∧ Probe.index τ 16=k ∧ Y.main=S.main ∧ Y.aux=S.aux ∧
      q≤177+13*k:=by
  unfold preface at A
  obtain ⟨a,b'⟩:=WordAudit.Foreign.Notify.segments A
  obtain ⟨U,p,first,m,u,count,neg,hp⟩:=signal (C:=C) (I:=I) a ptr small key
  have pos:go σ (pc+0)=σ:=(WordAudit.Foreign.Merge.stepEq (σ:=σ) (pos:=pc) atPc rfl rfl rfl).symm
  unfold passage at first
  rw [pos] at first
  have pc':(go σ (pc+5)).pc.val=pc+5:=idx_eq a.cap
  obtain ⟨τ,Y,path,finish,frame,answer,main,aux⟩:=run (C:=C) (I:=I) b' pc' (small.down (by decide)) count neg
  exact ⟨τ,Y,_,first.append path,finish,⟨frame.untouched,frame.data,frame.out⟩,answer,
    main.trans m,aux.trans u,by omega⟩

#print axioms load
end WordRAM.Native.Low32.Flat.Switch
