import WordAuditFreeze
namespace WordRAM.Native.Low32.Flat.Shuttle
open WordWide (lit)
open Ordinary Lean.Grind Freeze
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F:Type} [Field F] [DecidableEq F] {b f i n d r j k:Nat}
  {C:Codec F f} {I:InputROM b f} {σ:State b f} {code:List Code} {h:Mem b} {ρ:Env b}
open Probe (Lines)
variable {pc a c e l q y cost:Nat} {S U V:File b}

structure Card where
  x:Expr
  y:Expr
  z:Expr
  w:Expr
  batch:Cmd

def shuttle (p:Card) (pc:Nat) : List Code :=
  [.lit .ti 0,.branch (gap .width .ti) .zero (pc+9),
   .compute false .outer p.x,.compute false .inner p.y,.compute false .tj p.z,
   .compute false .blk p.w,.execute true p.batch,
   .compute false .ti (advance .ti),.branch .zero .zero (pc+1)]

variable {p:Card}
def Slot (p:Card) (pc a:Nat) (op:Code) : Prop := a<9 ∧ (shuttle p pc).getD a (.ordinary .abort)=op

variable {reg vr:Reg} {expr:Expr} {cmd:Cmd} {op:Code} {z:Int}

theorem decodeAt (layout:Lines b pc (shuttle p pc) code) (found:Slot p pc a op) :
    fetch code (go σ (pc+a))=op ∧ next (go σ (pc+a))=go σ (pc+(a+1)) := by
  have lt:=found.1
  have sz:Small b (pc+9):=layout.cap
  have hit:(go σ (pc+a)).pc.val=pc+a:=idx_eq (sz.down (by omega))
  constructor
  · unfold fetch
    rw [hit,layout.line a lt,found.2]
  rw [next,hit,Nat.add_assoc]
  rfl



theorem read (layout:Lines b pc (shuttle p pc) code)
    (found:Slot p pc a (.compute false reg expr)) (eval:Eval S.main S.env expr z cost) :
    passage C I σ code pc a (a+1) S (setReg S reg z) (cost+2) := by
  obtain ⟨r,step⟩:=decodeAt (σ:=σ) layout found
  refine .one ?_
  unfold Tick
  rw [r,←step]
  exact .compute eval eval.fits

theorem load (layout:Lines b pc (shuttle p pc) code)
    (found:Slot p pc a (.lit reg z)) (fit:Fits b z) :
    passage C I σ code pc a (a+1) S (setReg S reg z) 1 := by
  obtain ⟨r,step⟩:=decodeAt (σ:=σ) layout found
  refine .one ?_
  unfold Tick
  rw [r,←step]
  exact .lit _ fit

theorem write (layout:Lines b pc (shuttle p pc) code)
    (found:Slot p pc a (.execute true cmd)) (eval:Exec S.aux S.env cmd h cost) :
    passage C I σ code pc a (a+1) S {S with aux:=h} (cost+1) := by
  obtain ⟨r,step⟩:=decodeAt (σ:=σ) layout found
  refine .one ?_
  unfold Tick
  rw [r,←step]
  exact .execute eval

theorem jump (layout:Lines b pc (shuttle p pc) code)
    (found:Slot p pc a (.branch expr .zero (pc+c))) (eval:Eval S.main S.env expr z cost)
    (hit:z≤0) : passage C I σ code pc a c S S (cost+1+4) := by
  obtain ⟨r,_⟩:=decodeAt (σ:=σ) layout found
  have ev:=Do.branch (C:=C) (I:=I) (σ:=go σ (pc+a)) (H:=S) (target:=pc+c) eval Eval.zero
  unfold chosen at ev
  rw [ite_eq_left (by omega)] at ev
  refine .one ?_
  unfold Tick
  rw [r]
  exact ev

theorem skip (layout:Lines b pc (shuttle p pc) code)
    (found:Slot p pc a (.branch expr .zero (pc+c))) (eval:Eval S.main S.env expr z cost)
    (miss:0<z) : passage C I σ code pc a (a+1) S S (cost+1+4) := by
  obtain ⟨r,step⟩:=decodeAt (σ:=σ) layout found
  have ev:=Do.branch (C:=C) (I:=I) (σ:=go σ (pc+a)) (H:=S) (target:=pc+c) eval Eval.zero
  unfold chosen at ev
  rw [ite_eq_right (by omega),step] at ev
  refine .one ?_
  unfold Tick
  rw [r]
  exact ev


structure Ready (ρ:Env b) (d n:Nat) : Prop extends Const ρ where
  child:atReg ρ .dig d
  amount:atReg ρ .width n

structure Active (ρ:Env b) (d n i:Nat) : Prop extends Ready ρ d n where
  atI:atReg ρ .ti i

abbrev updated (ρ:Env b) (w x y z:Int) :=
  bind (bind (bind (bind ρ .outer w) .inner x) .tj y) .blk z

def Leaves (p:Card) (h a m:Mem b) (ρ:Env b) (budget:Nat) :=
  ∃w x y z s t r j k,
    Eval h ρ p.x w s ∧
    Eval h (bind ρ .outer w) p.y x t ∧
    Eval h (bind (bind ρ .outer w) .inner x) p.z y r ∧
    Eval h (bind (bind (bind ρ .outer w) .inner x) .tj y) p.w z j ∧
    Exec a (updated ρ w x y z) p.batch m k ∧ s+t+r+j+k≤budget

theorem one (L:Lines b pc (shuttle p pc) code)
    (state:Active S.env d n i) (lt:i<n) (work:Leaves p S.main S.aux h S.env cost) :
    ∃U q,passage C I σ code pc 1 1 S U q ∧ Active U.env d n (i+1) ∧
      U.main=S.main ∧ U.aux=h ∧ q≤30+cost := by
  obtain ⟨w,x,y,z,s,t,r,j,k,ew,ex,ey,ez,run,le⟩:=work
  have test:passage C I σ code pc 1 2 S S 10:=
    skip L (c:=9) ⟨by decide,rfl⟩ (Freeze.test state.toConst state.amount state.atI) (by omega)
  let A:=setReg S .outer w
  let B:=setReg A .inner x
  let D:=setReg B .tj y
  let E:=setReg D .blk z
  let G:File b:={E with aux:=h}
  let Y:=setReg G .ti (i+1:Nat)
  have a:passage C I σ code pc 2 3 S A (s+2):=read L ⟨by decide,rfl⟩ ew
  have b':passage C I σ code pc 3 4 A B (t+2):=read L ⟨by decide,rfl⟩ ex
  have c:passage C I σ code pc 4 5 B D (r+2):=read L ⟨by decide,rfl⟩ ey
  have d':passage C I σ code pc 5 6 D E (j+2):=read L ⟨by decide,rfl⟩ ez
  have e:passage C I σ code pc 6 7 E G (k+1):=write L ⟨by decide,rfl⟩ run
  have g:Const G.env:=⟨state.one,state.neg,state.space⟩
  have pos:atReg G.env .ti i:=state.atI
  have sm:Small b (i+1):=state.amount.small.down lt
  have inc:passage C I σ code pc 7 8 G Y 5:=read L ⟨by decide,rfl⟩ (Freeze.bump g pos sm)
  have tail:passage C I σ code pc 8 1 Y Y 6:=jump L ⟨by decide,rfl⟩ .zero (by decide)
  exact ⟨Y,_,((((((test.andThen a).andThen b').andThen c).andThen d').andThen e).andThen inc).andThen tail,
    ⟨⟨⟨state.one,state.neg,state.space⟩,state.child,state.amount⟩,one_bound sm⟩,rfl,rfl,by omega⟩

variable {rel:Nat→Mem b→Prop}
def Rule (p:Card) (n d cost:Nat) (h:Mem b) (rel:Nat→Mem b→Prop) :=
  ∀i<n,∀a ρ,Active ρ d n i→rel i a→∃m,Leaves p h a m ρ cost ∧ rel (i+1) m

theorem more (L:Lines b pc (shuttle p pc) code)
    (state:Active S.env d n i) (r:Rule p n d cost S.main rel)
    (init:rel i S.aux) (v:Nat) (size:i+v=n) :
    ∃U q,passage C I σ code pc 1 9 S U q ∧ Ready U.env d n ∧
      U.main=S.main ∧ rel n U.aux ∧ q≤10+(30+cost)*v := by
  induction v generalizing i S with
  | zero =>
    refine ⟨S,10,jump L ⟨by decide,rfl⟩ (Freeze.test state.toConst state.amount state.atI) (by omega),
      state.toReady,rfl,?_,by omega⟩
    exact (show i=n by omega) ▸ init
  | succ v ih =>
    obtain ⟨m,actions,next⟩:=r i (by omega) S.aux _ state init
    obtain ⟨U,q,run,act,st,eq,le⟩:=one (C:=C) (I:=I) (σ:=σ) L state (by omega) actions
    obtain ⟨V,k,rest,done,keep,last,le₂⟩:=ih act (st.symm ▸ r) (eq.symm ▸ next) (by omega)
    rw [Nat.mul_succ]
    exact ⟨V,_,run.andThen rest,done,keep.trans st,last,by omega⟩

theorem sweep (L:Lines b pc (shuttle p pc) code)
    (state:Ready S.env d n) (r:Rule p n d cost S.main rel) (init:rel 0 S.aux) :
    ∃U q,passage C I σ code pc 0 9 S U q ∧ Ready U.env d n ∧
      U.main=S.main ∧ rel n U.aux ∧ q≤11+(30+cost)*n := by
  let A:=setReg S .ti 0
  have kickoff:passage C I σ code pc 0 1 S A 1:=load L ⟨by decide,rfl⟩ fits_zero
  have start:Active A.env d n 0:=⟨⟨⟨state.one,state.neg,state.space⟩,state.child,state.amount⟩,one_bound small_zero⟩
  obtain ⟨V,k,rest,st,keep,last,le⟩:=more (C:=C) (I:=I) (σ:=σ) L start r init n (by omega)
  exact ⟨V,_,kickoff.andThen rest,st,keep,last,by omega⟩

#print axioms sweep
end WordRAM.Native.Low32.Flat.Shuttle
