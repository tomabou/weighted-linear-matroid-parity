import WordReleaseIron
namespace WordRAM.Native.Consult.Track
open Ordinary Probe ParityCode Lean.Grind FieldCPU Threaded Mixed
open ForestLine.Executable WordFredman
open PortChart.Exit.RoundState.Rotor ParityGuard
open StencilRelink (Frame Buffer)
open RollCode (Tape pack)
open PortBill (physical)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f pc n k D ret top i j hit miss emptyPc m d u A R w addr base : Nat}
  {inp : Input F P} {x : Ctrl F P} {X : Tape F}
  {C : Codec F f} {σ τ : State b f} {H : File b} {weights : Ix b → Word b}
  {S : FiveStore.Store F} {prog : List Code} {a : RollKernel.Recipe .rect (2*k) (4*k+1)}
  {s : Sheet F P} {name : Nat → Nat} {sc : Scalars P} {T : TensorBlocks.Table}
  {h : Enabled T sc inp s} {role : Role} {o vv : Nat → Int}
  {xs : List Cell} {owner : Cell → Nat} {dec : Coord → Option Nat}
  {M : Nat → Int} {V : Store}





open Low32 Low32.Chrono Low32.Chrono.Tint
open WordWide (lit)
open ParityUnits ParitySenderTrack ParityGrowthFork
variable {A₀ : Desk F P} {N t : Nat} {Y : Mem b} {ρ : Env b} {B₀ : Reg}

open WordBootGate (ownEnv captureAt)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open FieldCPU.Gift.Restore (Keeps)
open StencilPort (header)
variable {I : InputROM b f} {p q : Nat}

open FieldCPU.Gift.Restore (Open Pads raiseDir highRows highWidth visit)
open FieldCPU.Seal (kept)
open StencilStartup (directory)
open Pane (Directory)
open Roster (Slots)
open WordOrbit (Contact)
open WordBootAuxCPU (jumpAt)
open WordAudit.Foreign.Weave (OnHeader)
open Arena (Shown)
variable {Q : Slots} {D₀ : Nat→Nat} {K z p₁ : Nat} {G J : File b} {Z : Tape F}

variable {gatePc l exit : Nat}

open WordRAM.Native.Consult.Alias (AliasHeader)

open WordBootWiredImage (Tail)
open FieldCPU.Joined (Exits)
open RollKernel (Recipe)
open FieldCPU.Gift.Restore (visitEq prefixVisit)
variable {front rest back : List Code} {ex : Exits}


open Cross (Weak Light)
open Ingest (dir bit)
open WordBootWeightAbs (compAt)
open WordBootGate (ownEnv)
variable {I₀ J₀ : Nat} {v : A₀.LiveState sc} {r₀ : List Nat}
set_option maxHeartbeats 600000

variable {B₁ : Reg} {E : Expr}

namespace Flow
open ForestLine (Touch)
open WordField (Plan live)
open WordField.Gate (Spec spec)
open WordField.Painter (Job)
variable {L : File b} {E₀ E₁ E₂ E₃ : Expr} {B₂ : Reg}
set_option maxRecDepth 7200

variable {e : Feed} {r c : Nat} {rev : Bool} {a₀ a₁ : Nat} {υ : State b f}

open WordAudit.Foreign.Weave (Mounted aside emit installRig chargeRig)
open Arena (liftTape pinned)
open WordField.Painter (Rig)
variable {δ : WordAudit.Foreign.Weave.Slots} {J₀' : Spec} {Ω : Nat→Nat}

variable {src dst : Frontline F P} {U : FiveStore.Store F}
open WordField (Change Agree Indexed Counted Model)
open WordField.Gate (Safe)
open FiveStoreBudget (tick)

variable {A₁ : Nat}
open Portal.Track (fullProgram maskPC headPC)
open FieldCPU (producer quoteEdit prep)
open Portal (maskCharge)
open FiveStore (Op)
set_option maxHeartbeats 1300000


open Portal.Track (stationed anchor program)
open Bridge (mid)
variable {alt : Nat} {more : List Code}

open WordOrbit.Parent (Matches Used)
open WordOrbit.Stamp.Color (read)
variable {Y₀ Y₁ Y₂ : Mem b}

variable {resume : Nat}


variable {L₀ R₀ : Nat→Nat}

open WordOrbit.Address (axes)
open PortChart.Exit (Books)
open FieldCPU.Gift.Restore (Registers)
variable {s' : Sheet F P} {Q' : Slots} {γ : Nat}

variable {B : File b} {limit : Nat} 

variable {suffix : List Code}


namespace Fuse
open PortChart.Exit (latch)
open PortChart.Exit.Sweeper
open PortChart.Exit.Chronicle (reward Priced)
open WordField (birth detach)
open WordOrbit.Address (fresh advance)
open PortController (grand)
open WordOrbit.Stamp (Birth)
variable {D₁ E₅ : PortLedger.Record} {cut : Cutout} {g : Birth F P}
set_option maxHeartbeats 900000

variable {S₀ : Shelf F}

namespace Wire
open Stage.Layout (Region placedLength)
open WordAudit.Schur.Scratch (slot Saved Alias)
open WordField.Gate (blockCmd)
open WordRAM.Native.Consult.Track.Flow (seek)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8200
variable {r₁ c₁ pre₁ e₁ l₁:Nat}
open _root_.WordRAM.Native.Consult.Track.Flow.Fuse.Stage (unitCap flushUnit fees)
local notation "NN" => physical inp.n
local notation "WW" => width inp.n
local notation "DD" => directory a.tab inp.n
local notation "HH" => header a.tab

namespace Pick
open StencilCode (Runs block after act straight)
open RollCode (setI)
open ParityMachine (put)
def beginAt:List StencilCode.Atom:=[.mov 15 16,.set 24 0]
def steps:List StencilCode.Atom:=[.inc 15,.inc 15,.inc 15,.inc 24]
def code:StencilCode.Cmd:=.seq (StencilCode.block beginAt) (.seq (.loop 24 14 (StencilCode.block steps)) (.atom (.get 15 15)))
def tariff (N:Nat):=6*N+5

theorem motion (X:Tape F) (top:Nat) (ix:X.ix 14=top) (xlo:30<X.ix 16):
    ∃Z, Runs code X Z (6*top+4) ∧
      Z.ix 15=X.ix (X.ix 16 + 3*top) ∧ Z.mem=X.mem ∧ ∀j,j≠15→j≠24→Z.ix j=X.ix j:=by
  let I (i:Nat) (Y:Tape F):Prop:=Y.ix 15=X.ix 16+3*i ∧ Y.ix 24=i ∧
    Y.mem=X.mem ∧ ∀j,j≠15→j≠24→Y.ix j=X.ix j
  have start:I 0 (StencilCode.after X beginAt):=by
    refine ⟨rfl,rfl,rfl,?_⟩
    intro j a b; simp [beginAt,StencilCode.after,StencilCode.act,RollCode.setI,ParityMachine.put,a,b]
  have step:∀i,i<top→∀Y,I i Y→Y.ix 24<Y.ix 14 ∧ ∃Z,Runs (StencilCode.block steps) Y Z 4 ∧ I (i+1) Z:=by
    rintro i mi Y ⟨h,c,m,k⟩
    refine ⟨by rw [c,k 14 (by decide) (by decide),ix];exact mi,_,straight Y steps,?_,?_,m,?_⟩
    · simp [steps,StencilCode.after,StencilCode.act,RollCode.setI,ParityMachine.put,h];omega
    · simp [steps,StencilCode.after,StencilCode.act,RollCode.setI,ParityMachine.put,c]
    intro j a b;simp [steps,StencilCode.after,StencilCode.act,RollCode.setI,ParityMachine.put,a,b,k j a b]
  obtain ⟨Y,e,r,c,m,f⟩:=StencilCode.iterate I start step (by
    rintro Y ⟨_,c,_,k⟩;rw [c,k _ (by decide) (by decide),ix])
  have go:Runs code X (StencilCode.act Y (.get 15 15)) (2+(top*(4+2)+1+1)):=
    (straight X beginAt).seq (e.seq (Runs.atom Y _))
  refine ⟨_,go.mono (by omega),?_,m,?_⟩
  · simp [StencilCode.act,RollCode.setI,ParityMachine.put,r]
    exact f _ (by omega) (by omega)
  intro j a b;simp [StencilCode.act,RollCode.setI,ParityMachine.put,a,f j a b]
end Pick

def leanFeed:Feed:={growFeed with item:=.zero}
def fetchKeyAt (a:Recipe .rect (2*k) (4*k+1)) (rev:Bool) (p ret:Nat):List Code:=
  let q:=p+(StencilCode.size Pick.code+1)
  FieldCPU.place Pick.code p q ++ armAt a (.attach rev) q ret
def fetchKeyLen (a:Recipe .rect (2*k) (4*k+1)) (rev:Bool):Nat:=
  (StencilCode.size Pick.code+1)+armLen a (.attach rev)
def liftAt (a:Recipe .rect (2*k) (4*k+1)) (p ret:Nat):List Code:=
  let q:=p+2+rigLen a.tab
  let r:=q+fetchKeyLen a true
  [.branch hot .zero (p+2),.ordinary (.jump ret)] ++
    (Bind.body a.tab (p+2) leanFeed freshHigh q r ++
      (fetchKeyAt a true q ret ++ fetchKeyAt a false r ret))
def liftLen (a:Recipe .rect (2*k) (4*k+1)):Nat:=
  2+(rigLen a.tab+(fetchKeyLen a true+fetchKeyLen a false))
theorem leanSpan (T:TensorBlocks.Table) (p q r:Nat):
    (Bind.body T p leanFeed freshHigh q r).length=rigLen T:=by
  rw [Bind.body,List.length_append,List.length_append,WordAudit.Foreign.Weave.span,Bind.span];rfl
theorem fetchKeySpan (a:Recipe .rect (2*k) (4*k+1)) (rev:Bool) (p ret:Nat):
    (fetchKeyAt a rev p ret).length=fetchKeyLen a rev:=by
  rw [fetchKeyAt,List.length_append,placedLength,armSpan];rfl
theorem liftSpan (a:Recipe .rect (2*k) (4*k+1)) (p ret:Nat):(liftAt a p ret).length=liftLen a:=by
  simp only [liftAt,List.length_append,leanSpan,fetchKeySpan,liftLen];rfl

theorem cheaper (N:Nat):Bind.rate leanFeed freshHigh N+Pick.tariff N≤Bind.rate growFeed freshHigh N:=by
  have h:Tint.load freshBlock=151:=by decide
  simp only [Bind.rate,Bind.packSlots,Bank.price,Bank.bill,leanFeed,growFeed,Pick.tariff,
    h,show Tint.load .zero=1 by decide]
  omega

#print axioms Pick.motion
#print axioms liftSpan
#print axioms cheaper
end Wire
end Fuse
end Flow
end WordRAM.Native.Consult.Track
