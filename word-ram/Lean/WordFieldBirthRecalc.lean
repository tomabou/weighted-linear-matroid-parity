import WordFieldBirthHead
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


def localExpr:Expr→Bool
 | .reg r=> r==.labels || r==.scale || r==.old
 | .zero=>true
 | .add x y | .mul x y | .quot x y=>localExpr x && localExpr y
 | .load _ x y z | .test x y z=>localExpr x && localExpr y && localExpr z
 | .fold ..=>false

theorem recalc {h:Mem b} (v:Eval h ρ e val k) (ok:localExpr e=true)
    {γ:Env b} (a:ρ .labels=γ .labels) (n:ρ .scale=γ .scale) (s:ρ .old=γ .old):
    Eval h γ e val k:=by
  revert ok
  induction v using Eval.rec (motive_2:=fun _ _ _ _ _ _ _ _=>True) with
  | start | step =>trivial
  | fold=>intro bad;contradiction
  | zero=>intro _;exact .zero
  | reg r=>
    intro o
    simp only [localExpr,Bool.or_eq_true,beq_iff_eq] at o
    rcases o with (rfl|rfl)|rfl
    · rw [a];exact .reg _
    · rw [n];exact .reg _
    rw [s];exact .reg _
  | load _ _ _ l r t=>
    intro o;simp only [localExpr,Bool.and_eq_true] at o
    exact .load (l a n s o.1.1) (r a n s o.1.2) (t a n s o.2)
  | add _ _ sm l r =>
    intro o;simp only [localExpr,Bool.and_eq_true] at o
    exact .add (l a n s o.1) (r a n s o.2) sm
  | mul _ _ sm l r =>
    intro o;simp only [localExpr,Bool.and_eq_true] at o
    exact .mul (l a n s o.1) (r a n s o.2) sm
  | quot _ _ nz eq sm l r =>
    intro o;simp only [localExpr,Bool.and_eq_true] at o
    exact .quot (l a n s o.1) (r a n s o.2) nz eq sm
  | yes _ _ l r=>
    intro o;simp only [localExpr,Bool.and_eq_true] at o
    exact .yes (l a n s o.1.1) (r a n s o.1.2)
  | no _ ne _ l r=>
    intro o;simp only [localExpr,Bool.and_eq_true] at o
    exact .no (l a n s o.1.1) ne (r a n s o.2)

theorem scanRead {pc:Nat} {dst:Reg}
    (room:Small b pc) (entry:code.getD pc (.ordinary .abort)=.compute false dst e)
    (v:Reads H.main H.env e val) (ok:localExpr e=true)
    (mem:D.main=H.main)
    (a:H.env .labels=D.env .labels) (n:H.env .scale=D.env .scale) (s:H.env .old=D.env .old):
    ∃q,Tick C I code (atPC σ D pc) (.step (atPC σ (save D dst val) (pc+1))) q ∧ q≤load e+2 ∧ Fits b val:=by
  obtain ⟨_,y,l⟩:=v
  have p:=recalc y ok a n s
  rw [←mem] at p
  exact ⟨_,compAt room entry p y.fits,by omega,y.fits⟩
#print axioms scanRead
end Rise
end Account
end Bias
end WordRAM.Native
