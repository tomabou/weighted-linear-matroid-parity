import WordAuditAddress
import WordCPUFork
import WordAuditPositions
import WordAuditHistogram
namespace WordRAM.Native.Low32.Flat.Freeze
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}

open Reopen Reopen.Gauge
variable {w : Books P} {dir : Nat→Nat} {d : Nat} {ks : List Nat}

open WordOrbit.Raw (probe difference localDigit prior)
variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
variable {x : Sheet F P} {xs : List Nat} {T : TensorBlocks.Table}

open Probe (Lines)
variable {pc a c e l q y cost:Nat} {S U V:File b}

def gap (a c:Reg) : Expr := .add (.reg a) (.mul (.reg .scale) (.reg c))
def advance (a:Reg) : Expr := .add (.reg a) (.reg .labels)
def send : Cmd := .store .digit (.reg .old) (.reg .dig) .zero trim
def five : Expr := .add four (.reg .labels)

def freeze (pc:Nat) : List Code :=
  [.lit .old 0,
   .branch (gap .terms .old) .zero (pc+15),
   .compute false .tj (.reg .width),
   .compute false .blk owner,
   .compute false .ti rootAt,
   .compute false .tj right,
   .lit .dig 0,
   .branch (gap .blocks .dig) .zero (pc+13),
   .compute false .seen priorDigit,
   .compute false .hit takeDigit,
   .execute true send,
   .compute false .dig (advance .dig),
   .branch .zero .zero (pc+7),
   .compute false .old (advance .old),
   .branch .zero .zero (pc+1),
   .compute false .width (.mul five (.reg .terms)),
   .compute false .labels (.reg .terms),
   .lit .scale 1,
   .lit .terms 2,
   .execute true WordAudit.Radix.build]

def passage (C:Codec F f) (I:InputROM b f) (σ:State b f) (code:List Code)
    (pc a c:Nat) (S U:File b) (cost:Nat) :=
  Run C I code ⟨go σ (pc+a),S⟩ (.step ⟨go σ (pc+c),U⟩) cost

theorem passage.andThen (ab:passage C I σ code pc a c S U q)
    (bc:passage C I σ code pc c e U V l) :
    passage C I σ code pc a e S V (q+l) := Run.append ab bc

def Slot (pc a:Nat) (op:Code) : Prop := a<20 ∧ (freeze pc).getD a (.ordinary .abort)=op

variable {reg vr:Reg} {expr:Expr} {cmd:Cmd} {op:Code} {z:Int}

theorem decodeAt (layout:Lines b pc (freeze pc) code) (found:Slot pc a op) :
    fetch code (go σ (pc+a))=op ∧ next (go σ (pc+a))=go σ (pc+(a+1)) := by
  have lt:=found.1
  have sz:Small b (pc+20):=layout.cap
  have hit:(go σ (pc+a)).pc.val=pc+a:=idx_eq (sz.down (by omega))
  constructor
  · unfold fetch
    rw [hit,layout.line a lt,found.2]
  rw [next,hit,Nat.add_assoc]
  rfl

def setReg (file:File b) (reg:Reg) (z:Int):File b:={file with env:=bind file.env reg z}

theorem read (layout:Lines b pc (freeze pc) code)
    (found:Slot pc a (.compute false reg expr)) (eval:Eval S.main S.env expr z cost) :
    passage C I σ code pc a (a+1) S (setReg S reg z) (cost+2) := by
  obtain ⟨r,step⟩:=decodeAt (σ:=σ) layout found
  refine .one ?_
  unfold Tick
  rw [r,←step]
  exact .compute eval eval.fits

theorem load (layout:Lines b pc (freeze pc) code)
    (found:Slot pc a (.lit reg z)) (fit:Fits b z) :
    passage C I σ code pc a (a+1) S (setReg S reg z) 1 := by
  obtain ⟨r,step⟩:=decodeAt (σ:=σ) layout found
  refine .one ?_
  unfold Tick
  rw [r,←step]
  exact .lit _ fit

theorem write (layout:Lines b pc (freeze pc) code)
    (found:Slot pc a (.execute true cmd)) (eval:Exec S.aux S.env cmd h cost) :
    passage C I σ code pc a (a+1) S {S with aux:=h} (cost+1) := by
  obtain ⟨r,step⟩:=decodeAt (σ:=σ) layout found
  refine .one ?_
  unfold Tick
  rw [r,←step]
  exact .execute eval

theorem jump (layout:Lines b pc (freeze pc) code)
    (found:Slot pc a (.branch expr .zero (pc+c))) (eval:Eval S.main S.env expr z cost)
    (hit:z≤0) : passage C I σ code pc a c S S (cost+1+4) := by
  obtain ⟨r,_⟩:=decodeAt (σ:=σ) layout found
  have ev:=Do.branch (C:=C) (I:=I) (σ:=go σ (pc+a)) (H:=S) (target:=pc+c) eval Eval.zero
  unfold chosen at ev
  rw [ite_eq_left (by omega)] at ev
  refine .one ?_
  unfold Tick
  rw [r]
  exact ev

theorem skip (layout:Lines b pc (freeze pc) code)
    (found:Slot pc a (.branch expr .zero (pc+c))) (eval:Eval S.main S.env expr z cost)
    (miss:0<z) : passage C I σ code pc a (a+1) S S (cost+1+4) := by
  obtain ⟨r,step⟩:=decodeAt (σ:=σ) layout found
  have ev:=Do.branch (C:=C) (I:=I) (σ:=go σ (pc+a)) (H:=S) (target:=pc+c) eval Eval.zero
  unfold chosen at ev
  rw [ite_eq_right (by omega),step] at ev
  refine .one ?_
  unfold Tick
  rw [r]
  exact ev

theorem test (p:Const ρ) (bound:atReg ρ reg i) (pos:atReg ρ vr j) :
    Eval h ρ (gap reg vr) ((i:Int)+ -1*j) 5 := by
  have is:Small b i:=bound.small
  have js:Small b j:=pos.small
  unfold Small at is js
  exact .add (var_read bound) (.mul (var_read p.neg) (var_read pos) (by unfold Fits;omega))
    (by unfold Fits;omega)

theorem bump (p:Const ρ) (pos:atReg ρ reg i) (sm:Small b (i+1)) :
    Eval h ρ (advance reg) (i+1:Nat) 3 := by
  have fit:=nat_fits sm
  rw [Int.natCast_add] at fit ⊢
  exact .add (var_read pos) (var_read p.one) fit

structure Bars (ρ:Env b) (x:Sheet F P) (r n:Nat) : Prop extends Const ρ where
  start:atReg ρ .outer r
  cuts:atReg ρ .width x.book.cs.length
  work:atReg ρ .terms (axes x).length
  height:atReg ρ .blocks n
  cap:Small b (r+steps x.book (axes x))
  spaceRows:Small b (5*(axes x).length)

structure Point (ρ:Env b) (x:Sheet F P) (r n t:Nat) : Prop extends Bars ρ x r n where
  idx:atReg ρ .old t

structure Pair (ρ:Env b) (x:Sheet F P) (r n t d:Nat) : Prop extends Point ρ x r n t where
  row:atReg ρ .ti (physical x r (atAxis (axes x) t))
  root:atReg ρ .tj (physical x r (refAxis x.book (atAxis (axes x) t)))
  col:atReg ρ .dig d

structure Snapshot (h:Mem b) (x:Sheet F P) (dir:Nat→Nat) (r n:Nat) : Prop extends Scene h x dir r where
  nd:(axes x).Nodup
  bound:∀i∈axes x,Within n (get h .gram 0 (physical x r i)) 16

theorem Point.setup (p:Point S.env x r n t) (s:Snapshot S.main x dir r n)
    (L:Lines b pc (freeze pc) code) (mt:t<(axes x).length) :
    ∃ U cost, passage C I σ code pc 2 7 S U cost ∧
      Pair U.env x r n t 0 ∧ U.aux=S.aux ∧ U.main=S.main ∧
      cost≤40+68*x.book.cs.length+26*(axes x).length := by
  let A:=setReg S .tj x.book.cs.length
  have a:passage C I σ code pc 2 3 S A 3:=
    read L ⟨by decide,rfl⟩ (var_read p.cuts)
  have unit:At A.env r x.book.cs.length t:=
    ⟨⟨p.one,p.neg,p.space⟩,p.start,one_bound p.cuts.small,p.idx⟩
  obtain ⟨u,src,lim⟩:=locate s.toScene unit mt
  let i:=atAxis (axes x) t
  let j:=refAxis x.book i
  let B:=setReg A .blk (dir j)
  have b':passage C I σ code pc 3 4 A B (u+2):=read L ⟨by decide,rfl⟩ src
  have ub:At B.env r x.book.cs.length t:=
    ⟨⟨unit.one,unit.neg,p.space⟩,unit.start,unit.cuts,unit.idx⟩
  have addr:Eval B.main B.env rootAt (physical x r i) 9:=by
    unfold i
    rw [physicalAt s.nd mt]
    exact ub.rootAt (p.cap.down (by unfold steps;omega))
  let D:=setReg B .ti (physical x r i)
  have c':passage C I σ code pc 4 5 B D 11:=read L ⟨by decide,rfl⟩ addr
  have ud:At D.env r x.book.cs.length t:=
    ⟨⟨ub.one,ub.neg,p.space⟩,ub.start,ub.cuts,ub.idx⟩
  have mj:j∈axes x:=s.ref (axis_mem mt)
  have target:atReg D.env .blk (dir j):=by
    change atReg (bind (bind A.env .blk (dir j)) .ti (physical x r i)) .blk (dir j)
    exact one_saved (one_bound (show Small _ (dir j) from
      p.start.small.down (Nat.le_of_lt (s.data.dim _ mj)))) (by decide)
  have rows:atReg D.env .terms (axes x).length:=p.work
  obtain ⟨w,key,fee⟩:=resolve s.toScene ud s.nd mj target rows p.cap
  let E:=setReg D .tj (physical x r j)
  have d':passage C I σ code pc 5 6 D E (w+2):=read L ⟨by decide,rfl⟩ key
  let Z:=setReg E .dig 0
  have e':passage C I σ code pc 6 7 E Z 1:=load L ⟨by decide,rfl⟩ fits_zero
  have t₁:atReg D.env .ti (physical x r i):=by
    simp [D,setReg,atReg,bind,decode addr.fits]
  have t₂:atReg E.env .tj (physical x r j):=by
    simp [E,setReg,atReg,bind,decode key.fits]
  have col:atReg Z.env .dig (0:Nat):=by simp [Z,setReg,atReg,bind,decode (@fits_zero b)]
  have saved:Point Z.env x r n t:=
    ⟨⟨⟨p.one,p.neg,p.space⟩,p.start,p.cuts,p.work,p.height,p.cap,p.spaceRows⟩,p.idx⟩
  exact ⟨Z,_,(((a.andThen b').andThen c').andThen d').andThen e',⟨saved,t₁,t₂,col⟩,rfl,rfl,by omega⟩

#print axioms Point.setup
#print axioms read
#print axioms skip
end WordRAM.Native.Low32.Flat.Freeze
