import WordFieldSeedFeed

namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}



namespace Bias
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt role)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open Low32.Salary (parent)
open Reopen (tip)
variable {K n d : Nat} {D : File b}
  {post' : Sheet F P} {ok : Ready sc u a} {G E:PortLedger.Record} {bill:Bill}

namespace Account
variable {V':Store} {M':Nat→Int} {U:File b} {loss:Option Nat} {gate:Option (Stamp.Birth F P)}
  {todo:List Nat} {X:ParityPrice.Lex P}

namespace Seeds
open Low32 (Const)
open Low32.Ingest (bit)
open Low32.Chrono (Present)
open Low32.Chrono.Tint (Model)
open WordBootGate (save captureAt ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open WordWide (lit)
open PortBill (physical)
open Reentry (ReadyFile)
variable {N p price:Nat} {front tail:List Code}

open WordBootAuxCPU (jumpAt)

def test := Expr.add (.reg .ti) (.mul (.reg .scale) (.reg .old))
def leftRow := Expr.load .gram (lit 13) (.reg .old) .zero
def focus := Expr.load .gram (lit 13) .zero (.reg .labels)
def top (pc:Nat) : List Code :=
  [.lit .old 0,.capture .ti (.reg 19),.branch test .zero (pc+48),
   .compute false .tj eligible,.compute false .old (.add (.reg .old) (.reg .labels)),
   .branch (.reg .tj) .zero (pc+1),.compute false .outer leftRow,.lit .inner 0,
   .compute false .seen focus]
def jump (pc:Nat):List Code:=[.ordinary (.jump (pc+1))]
def block (pc:Nat):=top pc ++ issue ++ jump pc

theorem branch {expr:Expr} {z:Int} {t q:Nat}
    (room:Small b p) (read:code.getD p (.ordinary .abort)=.branch expr .zero t)
    (e:Eval H.main H.env expr z q):
    Tick C I code (atPC σ H p) (.step (atPC σ H (if z≤0 then t else p+1))) (q+5):=by
  unfold Tick Native.fetch atPC
  change Do C I (go σ p) H (code.getD (idx b p).val _) _ _
  rw [idx_eq room,read]
  have v:=Do.branch (C:=C) (I:=I) (σ:=go σ p) (H:=H) (target:=t) e zero_read
  simp only [chosen,Ordinary.next,go,idx_eq room] at v
  split
  next h=>rw [ite_eq_left (by omega)] at v;exact v
  next h=>rw [ite_eq_right (by omega)] at v;exact v

theorem head (front tail:List Code) (pc:Small b (front.length+47)) (c:Const H.env)
    (v:atReg H.env .old i) (n:Probe.index σ 19=N) (lt:i≤N):
    Run C I (front++block front.length++tail) (atPC σ H (front.length+1))
      (.step (atPC σ (save H .ti N) (if i=N then front.length+48 else front.length+3))) 13:=by
  let A:=save H .ti N
  have e:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.ti) (a:=.reg 19)
    (pc.down (show front.length+1≤_ by omega)) (WordBootCell.embedded front (block front.length) tail 1 (by change 1<48;decide))
  change labelAt σ (.reg 19)=N at n;rw [n] at e
  have size:Small b N:=by rw [←n];exact (σ.ix (idx b 19)).isLt
  have ok:atReg A.env .ti N:=ownEnv H .ti (nat_fits size)
  have hi:atReg A.env .old i:=v
  have neg:atReg A.env .scale (-1):=c.neg
  have small:Fits b ((-1:Int)*i):=by rw [Int.neg_one_mul];exact size.down (by omega)
  have width:Fits b ((N:Int)+(-1:Int)*i):=size.down (by omega)
  have ev:Eval A.main A.env test ((N:Int)+(-1:Int)*i) 5:=
    .add (var_read ok) (.mul (var_read neg) (var_read hi) small) width
  have g:=branch (C:=C) (I:=I) (σ:=σ) (H:=A) (t:=front.length+48)
    (pc.down (show front.length+2≤_ by omega)) (WordBootCell.embedded front (block front.length) tail 2 (by change 2<48;decide)) ev
  by_cases eq:i=N
  · rw [ite_eq_left (by omega)] at g;rw [ite_eq_left eq];exact .more e (.one g)
  rw [ite_eq_right (by omega)] at g;rw [ite_eq_right eq];exact .more e (.one g)

def stepped (H:File b) (N i:Nat) (r:Bool):File b:=
  save (save (save H .ti N) .tj (bit r)) .old (i+1:Nat)

theorem scan (front tail:List Code) (pc:Small b (front.length+47)) (c:Const H.env)
    (v:atReg H.env .old i) (n:Probe.index σ 19=N) (lt:i<N) (ok:Ready sc u a) (tag:Tag H a N):
    ∃q,Run C I (front++block front.length++tail) (atPC σ H (front.length+1))
      (.step (atPC σ (stepped H N i (decide (role a i=.plus)))
        (if role a i=.plus then front.length+6 else front.length+1))) q ∧ q≤104:=by
  let f:=decide (role a i=.plus)
  let A:=save H .ti N
  let B:=save A .tj (bit f)
  let Z:=save B .old (i+1:Nat)
  have cs:Const A.env:=⟨c.one,c.neg,c.space⟩
  have h:=head (C:=C) (I:=I) front tail pc c v n (Nat.le_of_lt lt)
  rw [ite_eq_right (by omega)] at h
  have bs:Fits b (bit f):=c.fits (by cases f<;>decide)
  obtain ⟨q,l,fee⟩:=active (H:=A) tag ok cs v lt
  have t:=compAt (C:=C) (I:=I) (σ:=σ) (H:=A) (r:=.tj)
    (pc.down (show front.length+3≤_ by omega)) (WordBootCell.embedded front (block front.length) tail 3 (by change 3<48;decide)) l bs
  have sm:Small b N:=by rw [←n];exact (σ.ix (idx b 19)).isLt
  have ii:atReg B.env .old i:=v
  have one:atReg B.env .labels 1:=c.one
  have si:Fits b ((i:Int)+1):=sm.down (by omega)
  have u:=compAt (C:=C) (I:=I) (σ:=σ) (H:=B) (r:=.old)
    (pc.down (show front.length+4≤_ by omega)) (WordBootCell.embedded front (block front.length) tail 4 (by change 4<48;decide))
    (.add (var_read ii) (var_read one) si) si
  have y:atReg Z.env .tj (bit f):=ownEnv A .tj bs
  have r:=branch (C:=C) (I:=I) (σ:=σ) (H:=Z) (t:=front.length+1)
    (pc.down (show front.length+5≤_ by omega)) (WordBootCell.embedded front (block front.length) tail 5 (by change 5<48;decide)) (var_read y)
  have a₀:(if bit f≤0 then front.length+1 else front.length+5+1)=
      if role a i=.plus then front.length+6 else front.length+1:=by
    by_cases eq:role a i=.plus <;>simp [bit,f,eq]
  rw [a₀] at r
  refine ⟨_,h.append (.more t (.more u (.one r))),by omega⟩

#print axioms scan
end Seeds
end Account
end Bias
end WordRAM.Native
