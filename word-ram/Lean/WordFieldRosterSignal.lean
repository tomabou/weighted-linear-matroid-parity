import WordFieldRosterIssue
import WordFieldRosterAssigned
import WordGaugeLaunch
import WordBootWeightInit
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster.Journal
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} {pick : Nat→Bool}



open Carry.Switch.Residual (Dues)
variable {N : Nat}



variable {g z' : Mem b} {e₀ e₁ : Expr} {k' : Nat}

open WordOrbit.Stamp (Patch Birth rest charge)
variable {W : Books P} {loss : Option Nat} {gate : Option (Birth F P)}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : Ordinary.State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}
open PortBill (physical)
open WordRelative.Source (Reach)
open Chrono Chrono.Tint ParityUnits
variable {tick : WordAudit.Tick F P} {rel : Bool}

inductive Mode where
  | skip
  | hot
  | fold

def Mode.expr : Mode → Expr
  | .skip=>.zero
  | .hot=>.reg .labels
  | .fold=>Chamber.gate

def current (x : Sheet F P) (i j : Nat) : Birth F P :=
  ⟨x.line.desk,x.line.desk.indexedFork i j,0,0,0⟩

inductive Signal (h : Mem b) (N : Nat) (x : Sheet F P) (bill : Bill) : Mode→Prop
  | pulse (quiet : bill.edits=0) (cool : bill.hot=0) : Signal h N x bill .skip
  | plain (none : x.line.desk.meet=none) (cool : bill.hot=0) : Signal h N x bill .skip
  | move {i j : Nat} (hit : x.line.desk.meet=some (i,j)) (cool : bill.hot=0)
      (simple : x.line.desk.route x.line.mark (x.line.desk.indexedFork i j)≠.fuse) :
      Signal h N x bill .skip
  | paid (spent : bill.releases=1) (hot : bill.hot=1) : Signal h N x bill .hot
  | fold {i j : Nat} {U : Units x.line.desk.s.g Nat} (hit : x.line.desk.meet=some (i,j))
      (edit : bill.edits=1) (no : bill.releases=0)
      (keep : x.line.desk.route x.line.mark (x.line.desk.indexedFork i j)=.fuse)
      (v : Double.Valid N (current x i j) U) (tree : Fork U i j (current x i j).fork)
      (live : Relay.Live h N x.line.desk.s) (seen : Double.Forest h N (current x i j))
      (data : Model h N x.line.desk) :
      Signal h N x bill .fold

variable {mode : Mode}

theorem Signal.read (s : Signal h N x bill mode) (a : Const ρ) (n : atReg ρ .terms N) :
    ∃k, Eval h ρ mode.expr (Stamp.added x bill).toNat k ∧ k≤6+300*N := by
  cases s with
  | pulse quiet cool =>
    have e : Stamp.added x bill=false:=by simp [Stamp.added,quiet,cool]
    rw [e];exact ⟨_,zero_read,by omega⟩
  | plain none cool =>
    have e : Stamp.added x bill=false:=by simp [Stamp.added,none,cool]
    rw [e];exact ⟨_,zero_read,by omega⟩
  | move hit cool simple =>
    have e : Stamp.added x bill=false:=by
      simp only [Stamp.added,hit,Option.bind_some,cool]
      unfold Stamp.created;dsimp only
      split <;>simp_all
    rw [e];exact ⟨_,zero_read,by omega⟩
  | paid spent hot =>
    have e : Stamp.added x bill=true:=by simp [Stamp.added,spent,hot]
    rw [e];exact ⟨_,var_read a.one,by omega⟩
  | @fold i j U hit edit no keep v tree live seen data =>
    obtain ⟨k,r,lim⟩:=Chamber.estimate v tree live seen data a n
    have e : ((Stamp.added x bill).toNat:Int)=bit (Chamber.armed (current x i j)):=by
      simp only [Stamp.added,no,edit,ite_true,ite_eq_right (by decide : (1:Nat)≠0),hit,
        Option.bind_some,Stamp.created,keep,Stamp.fresh,Chamber.armed,current,bit]
      have aux (o:Option Nat) (f:Nat→Birth F P) :
          ((o.map f).isSome.toNat:Int)=if o.isSome then 1 else 0:=by cases o <;>rfl
      exact aux _ _
    rw [e];exact ⟨_,r,lim⟩

def lossWord (rel : Bool) : Code := if rel then .capture .old (.reg 14) else .lit .old (-1)

def mount (rel : Bool) (mode : Mode) : List Code :=
  [.lit .labels 1,.lit .scale (-1),.capture .terms (.reg 19),lossWord rel,
   .compute false .blk mode.expr]

structure Keyed (σ : Ordinary.State b f₀) (N : Nat) (loss : Option Nat) (rel : Bool) : Prop where
  size : Probe.index σ 19=N
  due : loss.isSome=rel
  winner : ∀k, loss=some k→Probe.index σ 14=k

theorem keyAt (k : Keyed σ N loss rel)
    (entry : prog.getD pc (.ordinary .abort)=lossWord rel) (room : Small b pc)
    (a : Const file.env) :
    ∃fee, Native.Tick C I prog (atPC σ file pc)
      (.step (atPC σ (save file .old (except loss)) (pc+1))) fee ∧ fee≤3 ∧
      atReg (save file .old (except loss)).env .old (except loss) := by
  rw [←k.due] at entry
  cases e : loss with
  | none =>
    rw [e] at entry
    have sm : Fits b (-1):=a.neg.fit
    exact ⟨_,WordBootWeightInit.litAt room entry sm,by decide,ownEnv _ _ sm⟩
  | some j=>
    rw [e] at entry
    have win : labelAt σ (.reg 14)=j:=k.winner _ e
    have t:=WordBootGate.captureAt (H:=file) (C:=C) (I:=I) (σ:=σ)
      (dst:=.old) (a:=.reg 14) room entry
    have sm:=WordBootGate.captured σ (.reg 14)
    rw [win] at t sm
    exact ⟨_,t,by decide,ownEnv _ _ sm⟩

#print axioms Signal.read
#print axioms keyAt
end Roster.Journal
end Salary
end WordRAM.Native.Low32
