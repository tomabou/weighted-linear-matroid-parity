import WordGiftHeaders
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


open Cross (FrameIn)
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

def total (m : Nat) (s s' : Sheet F P) := m+2*(WordOrbit.Raw.birth s s').length
def spend (inp : Input F P) (s s' : Sheet F P) (z : Nat) :=
  64+5600*physical inp.n+(WordOrbit.Raw.birth s s').length*z

structure SiteAt (b q : Nat) (prog : List Code) : Prop where
  headersAt : Lines b q headers prog
  area : Small b (q+105)
  scan : ∃front back:List Code,front.length=q+6 ∧ prog=front++Bias.Account.Rise.block front.length++back

theorem produced (site : SiteAt b q prog)
    (en : Enabled T sc inp s) (tr : Debit rd D₁ s' E₅ .edit)
    (en' : Enabled T sc inp s') (st : Stayed s s')
    (input : WordSize.Axis.Integers sc inp W)
    (cover : WordRoll.Covers (digits inp) (grand inp))
    (big : 2*WordSize.maxPrice inp W≤K)
    (sizes : Bias.Account.Rise.Room b (highWidth inp) K (highRows inp) maxRows billMax)
    (enough : total m s s'≤maxRows)
    (sm : Small b 66) (nreg : index σ 1=physical inp.n)
    (old : History B sc inp s V M m d) (roles : Flags B.main (physical inp.n) s'.line.desk)
    (tb : TripleTable B V M m (highRows inp) (highWidth inp) K) :
    ∃D t V' M',Run C I prog (atPC σ B q)
      (.step (atPC (WordBootCursor.write σ 19 (physical inp.n)) D (q+106))) t ∧
      t≤spend inp s s' billMax ∧ ReadyFile D (total m s s') ∧
      TripleTable D V' M' (total m s s') (highRows inp) (highWidth inp) K ∧
      Ledger D sc inp s' V' M' (digits inp) (total m s s') [] ∧
      (∀t<m,V' t=V t ∧ M' t=M t) ∧ Bias.Account.Rise.Shield s B D:=by
  obtain ⟨G,u,pos,low,cfg,table,pages⟩:=reload (C:=C) (I:=I) site.headersAt sm nreg old.head tb
  have history : History G sc inp s V M m d:=old.move sm (fun _ _ _ _ _=>by rw [pages])
  have flags : Flags G.main (physical inp.n) s'.line.desk:=by rw [pages];exact roles
  have size : Small b (physical inp.n):=nreg ▸ (σ.ix (idx b 1)).isLt
  obtain ⟨feed,ledger,_⟩:=history.step st tr en sm size cover flags
  obtain ⟨front,back,eq,g⟩:=site.scan
  have cap : Small b (front.length+99):=by rw [eq];exact site.area
  have copiedAt : index (WordBootCursor.write σ 19 (physical inp.n)) 19=physical inp.n:=
    write_read σ 19 size
  obtain ⟨D,t,V',M',go,rate,c₀,tab,z,keep,h⟩:=Bias.Account.Rise.loadFrom (C:=C) (I:=I) front back cap
    en' input cover big en tr copiedAt sizes cfg table feed ledger enough
  rw [←g,eq] at go
  have shield : Bias.Account.Rise.Shield s B G:=⟨fun _ _ _ _ _ _ _=>by rw [pages],fun _ _=>by rw [pages]⟩
  exact ⟨D,_,V',M',pos.append go,by unfold spend;omega,c₀,tab,z,keep,shield.trans h⟩

#print axioms produced

end Grow
end Flow
end WordRAM.Native.Consult.Track
