import WordHighPay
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



namespace Bias.Pay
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


open WordRelative.Signed (rawSource)
open Low32.Salary (amount cent formula)
variable {a₁:Sheet F P}



open Low32 (Const)
open Low32.Chrono (tracks)
open Low32.Chrono.Tint (number Reads load)
open Low32.Chrono.Relay (Live)
open Low32.Chrono.Tint.Photo (Archive shows)
open Low32.Ingest (bit dir)
open Account.Rise (see cursor seeRead prior readSame shown)
open WordWide (lit)
variable {N : Nat} {ρ:Env b} {h₀:Mem b}

open Low32.Chrono.Tint (iteE andE notE)
open Low32.Chrono (Present)
open Low32.Chrono.Tint.Photo (Taken)
open Raw.Affine (boss)
open Account.Rise (waiting same)
variable {final:Bool} {old now:Sheet F P}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open Low32.Chrono.Tint.Station (access)
open Low32.Chrono.Double (read)

variable {V':Store} {M':Nat→Int} {J:File b} {l:Nat} {A:Nat→Nat}

namespace Cycle
open WordBootGate (captureAt)
open WordBootAuxCPU (jumpAt)
open Probe (index)
open Centers (Intact)
variable {op:Expr} {body:List Code} {pc dest header fee:Nat}

def bound:=Expr.add (.reg .tj) (.mul (.reg .scale) (.reg .old))
def fork (pc header t:Nat) (op:Expr):List Code:=
  [.capture .tj (.reg header),.branch bound (.reg .labels) (pc+3+t+2),
   .branch op .zero (pc+3+t)]
def next (pc:Nat):List Code:=
  [.compute false .old (.add (.reg .old) (.reg .labels)),.ordinary (.jump pc)]
def codeAt (pc header:Nat) (op:Expr) (body:List Code):=
  fork pc header body.length op ++ body ++ next pc

theorem length : (codeAt pc header op body).length=body.length+5:=by
  simp only [codeAt,List.length_append,fork,next,List.length_cons,List.length_nil];omega

def afterCap (H:File b) (N:Nat):=save H .tj N

theorem capCfg (p:Published H i m):Published (afterCap H N) i m:=
  ⟨⟨p.src,p.dst,p.blk,p.dig⟩,p.fixed.one,p.fixed.neg,p.fixed.space⟩
theorem capTab (tb:TripleTable H V M m r w K):TripleTable (afterCap H N) V M m r w K:=
  ⟨tb.br,tb.bw,tb.aux,tb.main,tb.norm,tb.size⟩

theorem entrance (p:Published H i m) (fits:Small b N)
    (len:index σ header=N) (pc₁:Small b (pc+1)) (t:Nat)
    (e₁:code.getD pc (.ordinary .abort)=.capture .tj (.reg header))
    (e₂:code.getD (pc+1) (.ordinary .abort)=.branch bound (.reg .labels) t):
    Run C I code (atPC σ H pc)
      (.step (atPC σ (afterCap H N) (if i<N then pc+2 else t))) 13:=by
  let D:=afterCap H N
  have one:atReg D.env .labels 1:=p.fixed.one
  have neg:atReg D.env .scale (-1):=p.fixed.neg
  have old:atReg D.env .old (i+1:Nat):=p.src
  have n:atReg D.env .tj N:=ownEnv H .tj (nat_fits fits)
  have e:Eval D.main D.env bound ((N:Int)-(i+1:Nat)) 5:=by
    rw [show (N:Int)-(i+1:Nat)=(N:Int)+ -1*(i+1:Nat) by omega]
    have a:=p.src.small
    unfold Small at fits a
    exact .add (var_read n) (.mul (var_read neg) (var_read old)
      (by unfold Fits;omega)) (by unfold Fits;omega)
  have s:Tick C I code (atPC σ D (pc+1))
      (chosen (go σ (pc+1)) D ((N:Int)-(i+1:Nat)) 1 t) 10:=by
    unfold Tick Native.fetch atPC
    change Do C I (go σ (pc+1)) D (code.getD (idx b (pc+1)).val _) _ _
    rw [idx_eq pc₁,e₂]
    exact .branch e (var_read one)
  have eq:chosen (go σ (pc+1)) D ((N:Int)-(i+1:Nat)) 1 t =
      .step (atPC σ D (if i<N then pc+2 else t)):=by
    unfold chosen atPC Ordinary.next go
    rw [idx_eq pc₁]
    split <;> split <;> first | rfl | exfalso;omega
  rw [eq] at s
  have z:=captureAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.tj) (a:=.reg header)
    (pc₁.down (by omega)) e₁
  rw [show labelAt σ (.reg header)=N from len] at z
  exact .more z (.one s)

theorem gate (fit:Small b pc) (e:code.getD pc (.ordinary .abort)=.branch op .zero dest)
    (val:Reads H.main H.env op (bit final)):
    ∃q,Tick C I code (atPC σ H pc) (.step (atPC σ H (if final then pc+1 else dest))) q ∧
      q≤load op+5:=by
  obtain ⟨k,z,a⟩:=val
  have h:Tick C I code (atPC σ H pc) (chosen (go σ pc) H (bit final) 0 dest) (k+1+4):=by
    unfold Tick Native.fetch atPC
    change Do C I (go σ pc) H (code.getD (idx b pc).val _) _ _
    rw [idx_eq fit,e]
    exact .branch z zero_read
  refine ⟨_,?_,show k+1+4≤_ from by omega⟩
  have eq:chosen (go σ pc) H (bit final) 0 dest =
      .step (atPC σ H (if final then pc+1 else dest)):=by
    unfold chosen atPC Ordinary.next go
    rw [idx_eq fit]
    cases final <;>simp [bit]
  rwa [eq] at h

theorem advance (p:Published H i m) (tb:TripleTable H V M m r w K)
    (space:Small b (i+1+1)) (pc₁:Small b (pc+1))
    (e₁:code.getD pc (.ordinary .abort)=.compute false .old (.add (.reg .old) (.reg .labels)))
    (e₂:code.getD (pc+1) (.ordinary .abort)=.ordinary (.jump dest)):
    ∃D,Run C I code (atPC σ H pc) (.step (atPC σ D dest)) 6 ∧
      TripleTable D V M m r w K ∧ Published D (i+1) m ∧ D.main=H.main:=by
  have step:Eval H.main H.env (.add (.reg .old) (.reg .labels)) (i+1+1:Nat) 3:=by
    rw [Int.natCast_add]
    exact .add (var_read p.src) (var_read p.fixed.one) space
  let D:=save H .old (i+1+1:Nat)
  have a:=compAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=.old) (pc₁.down (by omega)) e₁ step step.fits
  have z:=jumpAt (C:=C) (I:=I) (σ:=σ) (H:=D) pc₁ e₂
  exact ⟨D,.more a (.one z),⟨tb.br,tb.bw,tb.aux,tb.main,tb.norm,tb.size⟩,
    ⟨⟨ownEnv H .old step.fits,p.dst,p.blk,p.dig⟩,p.fixed.one,p.fixed.neg,p.fixed.space⟩,rfl⟩

#print axioms entrance
#print axioms gate
#print axioms advance
end Cycle
end Bias.Pay
end WordRAM.Native
