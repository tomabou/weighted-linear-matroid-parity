import WordGiftEngrave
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
open FieldCPU.Seal (slot kept)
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

namespace Press
open Pane (address)
open StencilCode
open RollCode (setI)
variable {bl side link : Nat} {Y₁':Tape F}

def touchAt (d k q:Nat):=q=d ∨ q=d+1 ∨ q=d+2 ∨ q=k
structure Record (X Y:Tape F) (d k l r t:Nat):Prop where
  blk : Y.ix d=l
  flag : Y.ix (d+1)=r
  slot : Y.ix (d+2)=t
  link : Y.ix k=d
  same : ∀q, q≠10→¬touchAt d k q→Y.ix q=X.ix q

def tap (r:Nat):=StencilCode.block [.save 10 r,.inc 10]
theorem poke (lo:42≤d) (p:X.ix 10=d) (v:X.ix r=t):
    ∃Z,Runs (tap r) X Z 2 ∧ Z.mem=X.mem ∧ Z.ix d=t ∧ Z.ix 10=d+1 ∧
      ∀q,q≠10→q≠d→Z.ix q=X.ix q:=by
  let Z:=StencilCode.after X [.save 10 r,.inc 10]
  refine ⟨Z,straight _ _,rfl,?_,?_,?_⟩
  · simp [Z,StencilCode.after,act,setI,ParityMachine.put,p,v,show d≠10 by omega]
  · simp [Z,StencilCode.after,act,setI,ParityMachine.put,p,v,show 10≠d by omega]
  intro q u l;simp [Z,StencilCode.after,act,setI,ParityMachine.put,p,u,l]

def press:=Cmd.seq (Cmd.seq (Cmd.atom (.save 11 10)) (tap 14)) (Cmd.seq (tap 12) (tap 13))
theorem pen (lo:42≤d) (desk:d+2<k)
    (fork:X.ix 10=d) (key:X.ix 11=k) (pol:X.ix 12=r) (label:X.ix 13=t) (main:X.ix 14=l) :
    ∃Z,Runs press X Z 7 ∧ Z.mem=X.mem ∧ Record X Z d k l r t ∧ Z.ix 10=d+3:=by
  let A:=act X (.save 11 10)
  have fix (q:Nat)(h:q≠k):A.ix q=X.ix q:=by
    simp [A,act,setI,ParityMachine.put,key,h]
  have set:A.ix k=d:=by simp [A,act,setI,ParityMachine.put,key,fork]
  obtain ⟨B,e₁,h₁,b,p,s₁⟩:=poke (X:=A) lo ((fix 10 (by omega)).trans fork) ((fix 14 (by omega)).trans main)
  have side:B.ix 12=r:=(s₁ 12 (by decide) (by omega)).trans ((fix 12 (by omega)).trans pol)
  obtain ⟨L,e₂,h₂,y,p',s₂⟩:=poke (X:=B) (by omega : 42≤d+1) p side
  have id:L.ix 13=t:=(s₂ 13 (by decide) (by omega)).trans
    ((s₁ 13 (by decide) (by omega)).trans ((fix 13 (by omega)).trans label))
  obtain ⟨Z,e₃,h₃,w,p'',s₃⟩:=poke (X:=L) (by omega : 42≤d+2) p' id
  refine ⟨Z,((Runs.atom X (.save 11 10)).seq e₁).seq (e₂.seq e₃),h₃.trans (h₂.trans h₁),
    ⟨?_,?_,w,?_,?_⟩,p''⟩
  · rw [s₃ d (by omega) (by omega),s₂ d (by omega) (by omega),b]
  · rw [s₃ (d+1) (by omega) (by omega),y]
  · rw [s₃ k (by omega) (by omega),s₂ k (by omega) (by omega),s₁ k (by omega) (by omega),set]
  intro j u v;unfold touchAt at v
  rw [s₃ j u (by omega),s₂ j u (by omega),s₁ j u (by omega),fix j (by omega)]

def prep₀:List Atom:=[.mov 10 20,.mov 11 21,.set 12 0,.mov 13 16]
def prep₁:List Atom:=[.mov 11 22,.inc 12,.inc 13]
def stamp:=Cmd.seq (Cmd.seq (StencilCode.block prep₀) press)
  (Cmd.seq (StencilCode.block prep₁) press)

structure Dual (X Z:Tape F) (d k k' t l:Nat):Prop where
  headers : ∀z<2, Z.ix (d+3*z)=l ∧ Z.ix (d+3*z+1)=z ∧ Z.ix (d+3*z+2)=t+z
  first : Z.ix k=d
  second : Z.ix k'=d+3
  kept : ∀q, (q<10 ∨ 14≤q)→(q<d ∨ d+6≤q)→q≠k→q≠k'→Z.ix q=X.ix q

theorem pair (lo:42≤d) (p:d+6≤i) (q:d+6≤j) (ne:i≠j)
    (fork:X.ix 20=d) (key:X.ix 21=i) (key':X.ix 22=j) (top:X.ix 16=t) (main:X.ix 14=l):
    ∃Z,Runs stamp X Z 21 ∧ Z.mem=X.mem ∧ Dual X Z d i j t l:=by
  let A:=StencilCode.after X prep₀
  obtain ⟨Y,run,mem,p₀,next⟩:=pen (X:=A) lo (by omega : d+2<i) fork key rfl top main
  have pass (k:Nat)(s:k<10 ∨ 14≤k):A.ix k=X.ix k:=by
    simp [A,prep₀,StencilCode.after,act,setI,ParityMachine.put,show k≠10 by omega,show k≠11 by omega,
      show k≠12 by omega,show k≠13 by omega]
  let B:=StencilCode.after Y prep₁
  have mid (k:Nat)(s:k≤10 ∨ 14≤k):B.ix k=Y.ix k:=by
    simp [B,prep₁,StencilCode.after,act,setI,ParityMachine.put,show k≠11 by omega,
      show k≠12 by omega,show k≠13 by omega]
  have z (k:Nat)(s:k≠10)(v:k<d):Y.ix k=A.ix k:=p₀.same k s (by unfold touchAt;omega)
  have left:B.ix 11=j:=(z 22 (by decide) (by omega)).trans key'
  have label:B.ix 13=t+1:=congrArg (·+1) ((z 13 (by decide) (by omega)).trans (show A.ix 13=t from top))
  have side:B.ix 12=1:=congrArg (·+1) ((z 12 (by decide) (by omega)).trans (show A.ix 12=0 from rfl))
  have price:B.ix 14=l:=(z 14 (by decide) (by omega)).trans main
  obtain ⟨Z,run',mm,s₁,_⟩:=pen (X:=B) (by omega : 42≤d+3) (by omega : d+3+2<j)
    next left side label price
  have keep (k:Nat)(s:14≤k)(u:k<d+3∨d+6≤k)(w:k≠j):Z.ix k=Y.ix k:=
    (s₁.same _ (by omega) (by unfold touchAt;omega)).trans (mid _ (by omega))
  refine ⟨Z,((straight X prep₀).seq run).seq ((straight Y prep₁).seq run'),
    mm.trans mem,?_,(keep _ (by omega) (by omega) ne).trans p₀.link,s₁.link,?_⟩
  · intro k h;rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · exact ⟨(keep d (by omega) (by omega) (by omega)).trans p₀.blk,
        (keep (d+1) (by omega) (by omega) (by omega)).trans p₀.flag,
        (keep (d+2) (by omega) (by omega) (by omega)).trans p₀.slot⟩
    exact ⟨s₁.blk,s₁.flag,s₁.slot⟩
  intro k s w y h
  rw [s₁.same k (by omega) (by unfold touchAt;omega),mid _ (by omega),
    p₀.same k (by omega) (by unfold touchAt;omega),pass _ s]

#print axioms pair

def rotate₀ : List Atom := [.mov 10 17,.mov 11 18,.mov 12 20]
def rotate₁ : List Atom := [.mov 10 19,.mov 11 18,.inc 11,.mov 12 20,.inc 12,.inc 12,.inc 12]
def strip := Cmd.seq (Cmd.seq (StencilCode.block rotate₀) Slide.routine)
  (Cmd.seq (StencilCode.block rotate₁) Slide.routine)

theorem slideBoth (lo:42≤d) (m₁:i≤m) (m₂:j≤m+1)
    (start:X.ix 17=d+i) (end₀:X.ix 18=d+m) (pivot:X.ix 19=d+j) (val:X.ix 20=t):
    ∃Y Z,Runs strip X Z (3+(6*(m-i)+2)+(7+(6*(m+1-j)+2))) ∧ Z.mem=X.mem ∧
      Move X Y d m i t ∧ Move Y Z d (m+1) j (t+3) ∧
      (∀q,(q<10∨14≤q)→(q<d∨d+m+1<q)→Z.ix q=X.ix q):=by
  let A:=StencilCode.after X rotate₀
  obtain ⟨Y,g,h,w,c⟩:=Slide.insert (X:=A) (by omega) m₁ start end₀ val
  have s (k:Nat)(sv:k<10∨14≤k):A.ix k=X.ix k:=by
    simp [A,rotate₀,StencilCode.after,act,setI,ParityMachine.put,show k≠10 by omega,show k≠11 by omega,show k≠12 by omega]
  have e (k:Nat)(sv:k<10∨14≤k)(sp:k<d∨d+m<k):Y.ix k=X.ix k:=
    (c k (by unfold Slide.apart;omega) sp).trans (s k sv)
  let B:=StencilCode.after Y rotate₁
  have s' (k:Nat)(sv:k<10∨14≤k):B.ix k=Y.ix k:=by
    simp [B,rotate₁,StencilCode.after,act,setI,ParityMachine.put,show k≠10 by omega,show k≠11 by omega,show k≠12 by omega]
  have l:B.ix 10=d+j:=(e 19 (by decide) (by omega)).trans pivot
  have r:B.ix 11=d+(m+1):=congrArg (·+1) ((e 18 (by decide) (by omega)).trans end₀)
  have v:B.ix 12=t+3:=congrArg (·+3) ((e 20 (by decide) (by omega)).trans val)
  obtain ⟨Z,g',h',w',c'⟩:=Slide.insert (X:=B) (by omega) m₂ l r v
  refine ⟨Y,Z,((straight X rotate₀).seq g).seq ((straight Y rotate₁).seq g'),
    h'.trans h,⟨w.put,?_,?_⟩,⟨w'.put,?_,?_⟩,?_⟩
  · intro q hq;exact (w.before q hq).trans (s _ (by omega))
  · intro q hq vq;exact (w.after q hq vq).trans (s _ (by omega))
  · intro q hq;exact (w'.before q hq).trans (s' _ (by omega))
  · intro q hq vq;exact (w'.after q hq vq).trans (s' _ (by omega))
  intro q sq lq
  exact (c' q (by unfold Slide.apart;omega) (by omega)).trans ((s' q sq).trans (e _ sq (by omega)))

#print axioms slideBoth
end Press

end Fuse
end Flow
end WordRAM.Native.Consult.Track

