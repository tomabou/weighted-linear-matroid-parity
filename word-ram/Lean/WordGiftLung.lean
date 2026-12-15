import WordGiftStep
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

def blank (a : Recipe .rect (2*k) (4*k+1)) (c : Bool) :=
  StencilEdit.cmd a (.retire c)
def colPc (a : Recipe .rect (2*k) (4*k+1)) (pc : Nat) :=
  pc+13+(StencilCode.size (blank a false)+1)
def lung (a : Recipe .rect (2*k) (4*k+1)) (pc ret : Nat) :=
  firstTwo ++ walk (pc+2) (pc+8) ret ++ seek (pc+8) 20 donor ++
    FieldCPU.place (blank a false) (pc+13) (colPc a pc) ++ seek (colPc a pc) 20 donor ++
    FieldCPU.place (blank a true) (colPc a pc+5) (pc+6)
def len (a : Recipe .rect (2*k) (4*k+1)) :=
  20 + StencilCode.size (blank a false) + StencilCode.size (blank a true)

theorem lengthLung (a : Recipe .rect (2*k) (4*k+1)) (pc ret : Nat) :
    (lung a pc ret).length=len a:=by
  unfold lung len
  simp only [List.length_append,FieldCPU.place,List.length_map,StencilCode.length,
    List.length_cons,List.length_nil,show firstTwo.length=2 from rfl,
    show (walk (pc+2) (pc+8) ret).length=6 from rfl,
    show ∀t,(seek t 20 donor).length=5 from fun _=>rfl]
  omega

theorem seats (a : Recipe .rect (2*k) (4*k+1)) (front back : List Code) (ret : Nat)
    (cap : Small b (front.length+len a)) :
    Dispatch a b (front++lung a front.length ret++back) front.length (front.length+8)
      (colPc a front.length) ret:=by
  let pc:=front.length
  let p:=pc+8
  let q:=colPc a pc
  let code:=front++lung a pc ret++back
  have full : Lines b pc (lung a pc ret) code:=
    ⟨by rw [lengthLung];exact cap,fun i hi=>WordBootCell.embedded front _ back i hi⟩
  unfold lung at full
  obtain ⟨l₁,_⟩:=Sweep.split full
  obtain ⟨l₂,s₂⟩:=Sweep.split l₁
  obtain ⟨l₃,_⟩:=Sweep.split l₂
  obtain ⟨l₄,s₁⟩:=Sweep.split l₃
  obtain ⟨k₁,k₂⟩:=Sweep.split l₄
  let lead:=firstTwo++walk (pc+2) p ret++seek p 20 donor
  let A:=FieldCPU.place (blank a false) (pc+13) q
  let B:=seek q 20 donor
  let J:=FieldCPU.place (blank a true) (q+5) (pc+6)
  have short : lead.length=13:=rfl
  have lenA : A.length=StencilCode.size (blank a false)+1:=by simp [A,FieldCPU.place,StencilCode.length]
  have z : q=pc+(lead++A).length:=by rw [List.length_append,short,lenA];unfold q colPc;omega
  refine ⟨⟨⟨s₁,?_,?_,?_⟩,k₂⟩,k₁⟩
  · refine ⟨front++lead,B++J++back,?_,?_⟩
    · have e:(front++lead).length=pc+13:=by rw [List.length_append,short]
      unfold FieldCPU.link
      rw [e]
      change front++(lead++A++B++J)++back=front++lead++A++(B++J++back)
      simp only [List.append_assoc]
    rw [List.length_append,short]
  · change Lines b (pc+(lead++A).length) B code at s₂
    rw [←z] at s₂; exact s₂
  · refine ⟨front++(lead++A)++B,back,?_,?_⟩
    · have e:(front++(lead++A)++B).length=q+5:=by
        rw [List.length_append,List.length_append,show B.length=5 from rfl]
        exact congrArg (·+5) z.symm
      unfold FieldCPU.link
      rw [e]
      change front++(lead++A++B++J)++back=front++(lead++A)++B++J++back
      simp only [List.append_assoc]
    rw [List.length_append,List.length_append,show B.length=5 from rfl]
    exact congrArg (·+5) z

#print axioms seats

end Fuse
end Flow
end WordRAM.Native.Consult.Track

