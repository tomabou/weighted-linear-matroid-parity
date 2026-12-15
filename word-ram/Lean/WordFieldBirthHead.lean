import WordFieldBirthScan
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

namespace Rise
open Raw.Birth (Packet leftPrice rightPrice)
open Centers (Row)
variable {z old:Sheet F P} {d₀ sender:Nat} {g:Bool}

open Centers (Assembled addressPair)
variable {base N start : Nat} {tag ctr : Nat→Nat} {buf:Nat→Nat→Int}
  {rd:Ready sc u old}

open Low32 (Const)
open Low32.Ingest (bit)
open Low32.Chrono.Tint (Reads load)
open Low32.Chrono.Tint.Photo (Archive shows)
open WordWide (lit)
open Raw.Affine (boss oldTip)
variable {ρ:Env b} {e e₁ e₂:Expr} {val:Int} {slot page:Nat}

open Low32.Chrono (tracks)
open Low32.Chrono.Tint (Model number)
open PortBill renaming physical → capacityN
open WordBootGate (save captureAt ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
open Reentry (ReadyFile)
open Seeds (Kept)
variable {limit price:Nat}

open Seeds (test stepped branch jump)

theorem head (front tail:List Code) (pc:Small b (front.length+99)) (c:Const H.env)
    (v:atReg H.env .old i) (n:Probe.index σ 19=N) (lt:i≤N):
    Run C I (front++block front.length++tail) (atPC σ H (front.length+1))
      (.step (atPC σ (save H .ti N) (if i=N then front.length+100 else front.length+3))) 13:=by
  let A:=save H .ti N
  have e:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.ti) (a:=.reg 19)
    (pc.down (show front.length+1≤_ by omega)) (WordBootCell.embedded front (block front.length) tail 1 (by change 1<100;decide))
  change labelAt σ (.reg 19)=N at n;rw [n] at e
  have size:Small b N:=by rw [←n];exact (σ.ix (idx b 19)).isLt
  have ok:atReg A.env .ti N:=ownEnv H .ti (nat_fits size)
  have hi:atReg A.env .old i:=v
  have neg:atReg A.env .scale (-1):=c.neg
  have small:Fits b ((-1:Int)*i):=by rw [Int.neg_one_mul];exact size.down (by omega)
  have width:Fits b ((N:Int)+(-1:Int)*i):=size.down (by omega)
  have ev:Eval A.main A.env test ((N:Int)+(-1:Int)*i) 5:=
    .add (var_read ok) (.mul (var_read neg) (var_read hi) small) width
  have g:=branch (C:=C) (I:=I) (σ:=σ) (H:=A) (t:=front.length+100)
    (pc.down (show front.length+2≤_ by omega)) (WordBootCell.embedded front (block front.length) tail 2 (by change 2<100;decide)) ev
  by_cases eq:i=N
  · rw [ite_eq_left (by omega)] at g;rw [ite_eq_left eq];exact .more e (.one g)
  rw [ite_eq_right (by omega)] at g;rw [ite_eq_right eq];exact .more e (.one g)

theorem scan (front tail:List Code) (pc:Small b (front.length+99)) (c:Const H.env)
    (v:atReg H.env .old i) (n:Probe.index σ 19=N) (lt:i<N) (tr:Debit rd G a E bill) (tag:Feed H sc u old a V M dec m) (eq:N=capacityN u.n):
    ∃q,Run C I (front++block front.length++tail) (atPC σ H (front.length+1))
      (.step (atPC σ (stepped H N i (decide (i∈Raw.birth old a)))
        (if i∈Raw.birth old a then front.length+6 else front.length+1))) q ∧ q≤210:=by
  let f:=decide (i∈Raw.birth old a)
  let A:=save H .ti N
  let B:=save A .tj (bit f)
  let Z:=save B .old (i+1:Nat)
  have cs:Const A.env:=⟨c.one,c.neg,c.space⟩
  have h:=head (C:=C) (I:=I) front tail pc c v n (Nat.le_of_lt lt)
  rw [ite_eq_right (by omega)] at h
  have bs:Fits b (bit f):=c.fits (by cases f<;>decide)
  obtain ⟨q,l,fee⟩:=active (H:=H) tag tr (ρ:=A.env) cs v (by omega)
  have t:=compAt (C:=C) (I:=I) (σ:=σ) (H:=A) (r:=.tj)
    (pc.down (show front.length+3≤_ by omega)) (WordBootCell.embedded front (block front.length) tail 3 (by change 3<100;decide)) l bs
  have sm:Small b N:=by rw [←n];exact (σ.ix (idx b 19)).isLt
  have ii:atReg B.env .old i:=v
  have one:atReg B.env .labels 1:=c.one
  have si:Fits b ((i:Int)+1):=sm.down (by omega)
  have u:=compAt (C:=C) (I:=I) (σ:=σ) (H:=B) (r:=.old)
    (pc.down (show front.length+4≤_ by omega)) (WordBootCell.embedded front (block front.length) tail 4 (by change 4<100;decide))
    (.add (var_read ii) (var_read one) si) si
  have y:atReg Z.env .tj (bit f):=ownEnv A .tj bs
  have r:=branch (C:=C) (I:=I) (σ:=σ) (H:=Z) (t:=front.length+1)
    (pc.down (show front.length+5≤_ by omega)) (WordBootCell.embedded front (block front.length) tail 5 (by change 5<100;decide)) (var_read y)
  have a₀:(if bit f≤0 then front.length+1 else front.length+5+1)=
      if i∈Raw.birth old a then front.length+6 else front.length+1:=by
    by_cases eq:i∈Raw.birth old a <;>simp [bit,f,eq]
  rw [a₀] at r
  refine ⟨_,h.append (.more t (.more u (.one r))),by omega⟩


#print axioms scan
end Rise
end Account
end Bias
end WordRAM.Native
