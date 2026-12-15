import WordGrowCable
import WordGrowBook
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

namespace Stage

variable {R₀' L₀':Nat}


namespace Warm
open WordOrbit.Stamp (Patch)
variable {rd:Ready sc inp s} {bill:Bill}
theorem ofMeet (meet:s.line.desk.meet=some (i,j)) (ev:Event rd D₁ s' E₅ bill):bill=.edit:=by
  have ne:¬Closed s.line.desk.s.g s.line.desk.shelf.M:=by
    intro closed
    obtain ⟨⟨o,l,r⟩,e,v⟩:=rd.state.mounted.st.armed.ready.live.found meet
    rcases v with k|k
    · exact k (closed i j o (.inl ⟨l,r⟩) e)
    exact k (closed j i (Ne.symm o) (.inl ⟨r,l⟩) (by rw [Lean.Grind.AddCommMonoid.add_comm,e]))
  cases ev with
  | edit => rfl
  | join => rfl
  | rise => rfl
  | pulse x => exact False.elim (ne x)
  | release x => exact False.elim (ne x)

theorem targetPatch (meet:s.line.desk.meet=some (i,j)) (arcF:arc s.line i j=.fuse)
    (stem:s.line.desk.s.before (cell s.line i j)=some r):
    Patch s.book (target s i j).book none (some (event s.line i j r)):=by
  change Patch s.book (s.book.next s.line) none _
  rw [Books.next,meet]
  have fuse:s.line.desk.route s.line.mark (s.line.desk.indexedFork i j)=.fuse:=arcF
  have found:s.line.desk.s.before (s.line.desk.indexedFork i j)=some r:=stem
  have e:WordOrbit.Stamp.created s.line i j s.line.desk.vacant (s.line.desk.vacant+1)=
      some (event s.line i j r):=by
    simp only [WordOrbit.Stamp.created,fuse,WordOrbit.Stamp.fresh,found,Option.map_some];rfl
  rw [←e];exact WordOrbit.Stamp.join ..

theorem sizeOfBook (en:Enabled T sc inp s):s.book.cs.length≤physical inp.n:=by
  obtain ⟨ok,_,_,_,_,live⟩:=en.reached.authorized
  have le:(axes s).length≤6*grand inp:=(ok.state.bounded live).2
  have eq:(axes s).length=2*(grand inp+s.book.cs.length):=
    PortChart.Exit.RoundState.countAxes ok.state.mounted.st ok.state.even
  have sz:=(WordAudit.sizes en.legal).2.1
  omega

open Salary.Roster.Journal (Placed)
open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
structure Receipt (H B:File b) (s:Sheet F P) (N m:Nat):Prop where
  flags:Flags B.main N s.line.desk
  marks:Marker.Stored B.main s.line
  prs:Present B.main N (axes s)
  routes:Chrono.Record.Data B.main N s
  cfg:Const B.env
  dig:atReg B.env .dig 0
  hit:atReg B.env .hit m
  blk:atReg B.env .blk 1
  blocks:B.env .blocks=H.env .blocks
  width:B.env .width=H.env .width
  aux:B.aux=H.aux
  other:∀a,a≠.gram→ B.main a=H.main a
  keep:∀p,Small b p→p≠8→p≠15→∀j z,get B.main .gram p j z=get H.main .gram p j z

theorem Receipt.pull (h:Receipt H B (target s i j) N m) (z:SealAfter J H N s i j top R₀' L₀'):
    Placed B.main (target s i j) ∧ Chrono.Index B.main N (target s i j).book ∧
    Counter.Numbers B.main (target s i j) (top+2) ∧ History B.main (target s i j).book N:=by
  have q (p:Nat) (l:p≤14) (n:p≠8):=h.keep p (h.cfg.space.down (by omega)) n (by omega)
  have p₂:=q 2 (by decide) (by decide)
  have p₅:=q 5 (by decide) (by decide)
  have p₇:=q 7 (by decide) (by decide)
  have p₁₃:=q 13 (by decide) (by decide)
  have p₁₄:=q 14 (by decide) (by decide)
  exact ⟨⟨fun _ m=>(p₁₄ _ _).trans (z.placed.left _ m),fun _ m=>(p₁₄ _ _).trans (z.placed.right _ m),
    fun _ m=>(p₁₄ _ _).trans (z.placed.keys _ m),(p₅ _ _).trans z.placed.count⟩,
    ⟨fun _ m=>(p₂ _ _).trans (z.index.first _ m),fun _ m=>(p₂ _ _).trans (z.index.last _ m),
    fun _ m _ l=>(p₇ _ _).trans (z.index.bits _ m _ l)⟩,
    ⟨(p₁₃ _ _).trans z.counter.topAt,(p₁₃ _ _).trans z.counter.basis,(p₁₃ _ _).trans z.counter.reals⟩,
    ⟨fun _ m=>(p₂ _ _).trans (z.hist.left _ m),fun _ m=>(p₂ _ _).trans (z.hist.right _ m),z.hist.bound⟩⟩

def extraFuse (N:Nat):=(2000+Merge.merge.rate+Merge.rate)*(N+1)
theorem cap (N n:Nat) (h:n≤N):
    265+285+(Merge.fee N n+1+3+(4+N*110+1)+42+1)+1≤extraFuse N:=by
  unfold extraFuse Merge.fee Merge.growth
  rw [Nat.mul_add _ N 1,Nat.mul_one,Nat.add_mul,Nat.add_mul]
  rw [Nat.mul_comm Merge.merge.rate N,Nat.mul_comm Merge.rate N]
  omega

theorem capTurn (N:Nat):extraFuse N≤500000*(N+1):=Nat.mul_le_mul_right _ (by decide)
#print axioms ofMeet
#print axioms cap
end Warm
end Stage
end Fuse
end Flow
end WordRAM.Native.Consult.Track
