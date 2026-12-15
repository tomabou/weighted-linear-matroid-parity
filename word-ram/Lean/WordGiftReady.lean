import WordGiftPosted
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


namespace Grow
open Bias (Focused)
open Bias.Account (Ledger Seen)
open Bias.Account.Seeds (Kept)
open Bias.Account.Rise (Layout Provider)
open Tint.Photo (Taken Archive)
open PortController (grand)

open Low32.Salary.Gather (desc)
open WordClockMin (role)
variable {u₀ : Sheet F P} {buf : Nat→Nat→Int} {tag ctr : Nat→Nat}
  {V' : Store} {M' : Nat→Int} {E₄ : File b}
  {D₁ E₅ : PortLedger.Record} {rd : Ready sc inp s}
  {W billMax maxRows : Nat}
set_option maxHeartbeats 650000
set_option maxRecDepth 5300

open Reentry (ReadyFile)

open WordBootCursor (write_read)
variable {tail : List Code}

open Low32.Chrono.Tint.Photo (photograph)
variable {h₀ h₁ : Mem b}



open Virtual.Feed (Quoted quoteBill rows Register)
open WordAudit.Foreign.Weave (emit)
set_option maxHeartbeats 900000


open WordAudit.Clock.Agenda.Selector (warm)

theorem postFrom (site : Lines b q (prepare T q) prog)
    (headerSite : Lines b (q+37) (prompt T (q+37)) prog)
    (prefixAt : front.length=q+37+depth T)
    (entry : prog=front++Virtual.Feed.script front.length++tail)
    (ok:Small b (front.length+17))
    (weak : Weak T inp sc s name S X H n top Q V M D₀ m K)
    (disp : Display C x X σ n) (bf : Buffer T S (physical inp.n) (width inp.n) (directory T inp.n) X)
    (cfg : ReadyFile H m) (roles : Flags H.main (physical inp.n) s.line.desk)
    (mark : Marker.Stored H.main s.line) (live : Standing H sc inp s V M m Q.origin)
    (head : Small b (header T+5)) (a : Start prog inp (pack x X pc) n)
    (max:Small b (8*K)) (room:Room b 8 1 16 (highWidth inp))
    (size:Small b (rows (baseAt T inp.n) (physical inp.n))) (lo:m≤baseAt T inp.n)
    (fit:Small b (n+warm (physical inp.n))):
    let N:=physical inp.n
    let D:=directory T inp.n
    let z:=n+warm N
    ∃τ G u L R A,Run C I prog (atPC σ H q) (.step (atPC τ G (front.length+18))) u ∧
      u≤prebill T inp.n m ∧ Display C x X τ z ∧
      index τ 17=D+11*N ∧ index τ 19=N ∧ index τ 20=baseAt T inp.n ∧
      Posted T inp sc s name S X G z top Q V M D₀ m K L R A ∧
      (∀k,k≤4→∀i,get G.main .gram 13 i k=get H.main .gram 13 i k):=by
  have sm:=cfg.constants.space
  obtain ⟨η,B,u₀,path,b₀,d₀,h₀,pr⟩:=
    prepareAtWeak (I:=I) site weak disp bf cfg roles mark live head
  have d₁ : Display C x X (Ordinary.go η (q+37)) n:=⟨d₀.fixed,d₀.data,d₀.out,d₀.low⟩
  have init : (Ordinary.go η (q+37)).pc.val=q+37:=idx_eq (headerSite.cap.down (Nat.le_add_right _ _))
  obtain ⟨τ,u₁,headerRun,b₁,here,p₁,p₂,p₃,_,d₂⟩:=
    WordAudit.Clock.Agenda.Selector.warmRun (I:=I) (H:=B) d₁ bf a head headerSite init fit
  have e:τ.pc.val=front.length:=here.trans prefixAt.symm
  have eq : atPC τ B front.length=⟨τ,B⟩:=by
    rw [←e];simp only [atPC,Ordinary.go,show idx b τ.pc.val=τ.pc from Fin.ext (idx_eq τ.pc.isLt)]
  obtain ⟨G,u₂,L,R,A,quotes,b₂,v,keep,_⟩:=
    postAt (C:=C) (I:=I) pr p₂ p₃ max room size lo (Nat.le_add_right _ _) fit front tail ok
  rw [←entry,eq] at quotes
  exact ⟨τ,G,_,L,R,A,path.append (headerRun.append quotes),by unfold prebill;omega,
    d₂,p₁,p₂,p₃,v,fun k l i=>(keep 13 (sm.down (by decide)) (by decide) i k).trans (h₀ k l i)⟩

#print axioms postFrom

end Grow
end Flow
end WordRAM.Native.Consult.Track
