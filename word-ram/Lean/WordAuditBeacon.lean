import WordAuditShuttle
namespace WordRAM.Native.Low32.Flat.Shuttle
open WordWide (lit)
open Ordinary Lean.Grind Freeze
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F:Type} [Field F] [DecidableEq F] {b f i n d r j k l:Nat}
  {C:Codec F f} {I:InputROM b f} {σ:State b f} {code:List Code} {h old a y:Mem b} {ρ:Env b}
open Probe (Lines)
variable {pc q cost:Nat} {S U V:File b}

def link (i:Nat) := Expr.load .gram (lit 2) (.reg .dig) (lit i)
def choose := Expr.test (.load .gram (lit 7) (.reg .dig) (link 0)) (link 1) (link 0)
def physical := Expr.load .gram (lit 8) (lit 13) (.add choose (.reg .scale))
def pin := Cmd.store .label (.reg .dig) (lit 2) (.reg .labels) (.reg .outer)
def prime:List Code:=[.lit .labels 1,.lit .scale (-1),.capture .dig (.reg 17),
    .capture .width (.reg 19),.compute false .outer physical,.execute true pin]

def Apex (h:Mem b) (d x:Nat) :=
  ∃i j,Small b (i+1) ∧ Small b (j+1) ∧ get h .gram 2 d 0=i+1 ∧ get h .gram 2 d 1=j+1 ∧
    get h .gram 8 13 (if get h .gram 7 d (i+1)=0 then j else i)=x

theorem resolve (c:Ready ρ d n) (p:Apex h d k) :
    ∃cost,Eval h ρ physical k cost ∧ cost≤88:=by
  obtain ⟨i,j,si,sj,first,last,done⟩:=p
  have l:Eval h ρ (link 0) (i+1:Nat) 8:=by
    rw [Int.natCast_add,Int.natCast_one,←first]
    exact .load (c.literal 2 (by decide)) (var_read c.child) zero_read
  have r:Eval h ρ (link 1) (j+1:Nat) 10:=by
    rw [Int.natCast_add,Int.natCast_one,←last]
    exact .load (c.literal 2 (by decide)) (var_read c.child) (c.literal 1 (by decide))
  have b':=Eval.load (a:=.gram) (c.literal 7 (by decide)) (var_read c.child) l
  let m:=if get h .gram 7 d (i+1)=0 then j else i
  have value:∃q,Eval h ρ choose (m+1:Nat) q ∧ q≤36:=by
    unfold m
    split
    next eq=>rw [eq] at b';exact ⟨_,.yes b' r,by decide⟩
    next eq=>exact ⟨_,.no b' eq l,by decide⟩
  obtain ⟨q,v,bound⟩:=value
  have fit:Small b m:=by unfold m;split <;> unfold Small at * <;> omega
  have code:=Eval.add v (var_read c.neg) (by
    rw [show ((m+1:Nat):Int) + -1=m by omega];exact nat_fits fit)
  rw [show ((m+1:Nat):Int) + -1=m by omega] at code
  have lookup:=Eval.load (a:=.gram) (c.literal 8 (by decide)) (c.literal 13 (by decide)) code
  change get h .gram 8 13 m=k at done
  rw [done] at lookup
  exact ⟨_,lookup,by omega⟩

def anchor (h:Mem b) (d k:Nat) := put h .label d 2 1 k

theorem storeAnchor (c:Ready ρ d n) (x:atReg ρ .outer k) :
    Exec h ρ pin (anchor h d k) 9:=
  .store (var_read c.child) (c.literal 2 (by decide)) (var_read c.one) (var_read x)

open Probe (index)
variable {chunk:List Code} {op:Code} {m:Nat}

theorem pass (L:Lines b pc chunk code) (slot:m<chunk.length ∧ chunk.getD m (.ordinary .abort)=op)
    (act:Do C I (go σ (pc+m)) S op (onward (go σ (pc+m)) U) q) :
    passage C I σ code pc m (m+1) S U q := by
  have pos:(go σ (pc+m)).pc.val=pc+m:=idx_eq (L.cap.down (Nat.add_le_add_left (Nat.le_of_lt slot.1) pc))
  have toNext:next (go σ (pc+m))=go σ (pc+(m+1)):=by rw [next,pos,Nat.add_assoc];rfl
  refine .one ?_
  unfold Tick fetch
  change Do C I (go σ (pc+m)) S (code.getD (go σ (pc+m)).pc.val _) _ _
  rw [pos,L.line _ slot.1,slot.2,←toNext]
  exact act

theorem grab {reg:Reg} (L:Lines b pc chunk code)
    (slot:m<chunk.length ∧ chunk.getD m (.ordinary .abort)=.capture reg (.reg i))
    (src:index σ i=k) :
    passage C I σ code pc m (m+1) S (setReg S reg k) 3:=by
  have op:=Do.capture (C:=C) (I:=I) (σ:=go σ (pc+m)) (H:=S) reg (.reg i)
  rw [show labelAt (go σ (pc+m)) (.reg i)=k from src] at op
  exact pass L slot op

theorem launch (L:Lines b pc prime code) (p:Apex S.main d k)
    (size:Small b 66) (child:index σ 17=d) (span:index σ 19=n) :
    ∃U q,passage C I σ code pc 0 6 S U q ∧ Ready U.env d n ∧
      U.main=S.main ∧ U.aux=anchor S.aux d k ∧ q≤108 := by
  let A:=setReg S .labels 1
  let B:=setReg A .scale (-1)
  let D:=setReg B .dig d
  let E:=setReg D .width n
  have one:Small b 1:=size.down (by decide)
  have sd:Small b d:=child ▸ (σ.ix (idx b 17)).isLt
  have sn:Small b n:=span ▸ (σ.ix (idx b 19)).isLt
  have a:passage C I σ code pc 0 1 S A 1:=
    pass (op:=.lit .labels 1) L ⟨by decide,rfl⟩ (Do.lit _ one)
  have b₀:passage C I σ code pc 1 2 A B 1:=
    pass (op:=.lit .scale (-1)) L ⟨by decide,rfl⟩ (Do.lit _ one)
  have c:passage C I σ code pc 2 3 B D 3:=grab L ⟨by decide,rfl⟩ child
  have u:passage C I σ code pc 3 4 D E 3:=grab L ⟨by decide,rfl⟩ span
  have neg:atReg B.env .scale (-1):=by
    have f:Fits b (-1):=one
    simp [B,setReg,WordRAM.bind,atReg,decode f]
  have cnt:atReg A.env .labels (1:Nat):=one_bound one
  have kd:atReg D.env .dig d:=one_bound sd
  have t:Ready E.env d n:=⟨⟨cnt,neg,size⟩,kd,one_bound sn⟩
  obtain ⟨q,r,le⟩:=resolve t p
  let Y:=setReg E .outer k
  let Z:File b:={Y with aux:=anchor S.aux d k}
  have w:passage C I σ code pc 4 5 E Y (q+2):=
    pass (op:=.compute false .outer physical) L ⟨by decide,rfl⟩ (Do.compute r r.fits)
  have v:Ready Y.env d n:=⟨⟨t.one,t.neg,t.space⟩,t.child,t.amount⟩
  have e:atReg Y.env .outer k:=one_bound (show Small b k from r.fits)
  have z:passage C I σ code pc 5 6 Y Z 10:=
    pass (op:=.execute true pin) L ⟨by decide,rfl⟩ (Do.execute (storeAnchor v e))
  exact ⟨Z,_,((((a.andThen b₀).andThen c).andThen u).andThen w).andThen z,v,rfl,rfl,by omega⟩

#print axioms launch
end WordRAM.Native.Low32.Flat.Shuttle
