import WordGiftFuseCharge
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

def marks (N : Nat) (s : Frontline F P) (i j : Nat):=
  (List.range N).filter (fun d=>decide (d∈priceAt s i j))

theorem shorter (N : Nat) (s : Frontline F P) (i j : Nat) :
    (marks N s i j).length≤(priceAt s i j).length:=
  (List.nodup_range.filter _).length_le_of_subset (fun _ m=>_root_.of_decide_eq_true (List.mem_filter.mp m).2)

theorem detachments (v : Charge s i j r name top N D₁ E₅)
    (small : ∀k∈axes s,k<N) :
    Change s.line (s.line.joining i j) (plan s.line i j r) (marks N s.line i j) ∧
    2*(marks N s.line i j).length+reward D₁≤reward E₅:=by
  have le:=shorter N s.line i j
  refine ⟨⟨?_,v.action.eq⟩,(Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) _).trans v.loss⟩
  intro k l mk ml own keep
  apply v.action.keeps k l mk ml own
  intro m
  exact keep (List.mem_filter.mpr ⟨List.mem_range.mpr (small _ ml),decide_eq_true m⟩)

theorem literal (en : Enabled T sc inp s) (r k : Nat):
    k∈priceAt s.line i j ↔ Chrono.touched (event s.line i j r) k=true ∧
      s.line.mark (s.line.desk.s.g.block k)=some k:=by
  unfold priceAt Evict.donors
  simp only [List.mem_filterMap,Chrono.touched,decide_eq_true_eq]
  constructor
  · rintro ⟨x,m,e⟩
    obtain ⟨ax,eq,_⟩:=en.reached.authorized.1.state.mounted.st.escrow.marks _ _ e
    subst x
    exact ⟨⟨ax,m⟩,e⟩
  rintro ⟨⟨_,m⟩,e⟩
  exact ⟨_,m,e⟩

def sense (k : Reg):=
  Expr.test (fetch8 0 (.reg k)) .zero
    (iteE (Neck.included (.reg k))
      (Tint.eq (fetch8 18 (fetch8 0 (.reg k))) (moreE k)) .zero)

theorem read (en : Enabled T sc inp s) (r : Nat)
    (v : Double.Valid N (event s.line i j r) en.reached.authorized.1.state.mounted.st.armed.ready.live.family)
    (d : Double.Forest Y N (event s.line i j r))
    (mk : Marker.Stored Y s.line) (a : Const ρ) (z : atReg ρ B₀ k) (lt:k<N)
    (sn:Small b N) :
    Reads Y ρ (sense B₀) (bit (decide (k∈priceAt s.line i j))):=by
  have atKey:=fetch8Read (Y:=Y) a (.reg z) (k:=0) (by decide)
  rw [d.rows k lt] at atKey
  change Reads Y ρ _ (if k∈axes s then s.line.desk.s.g.block k+1 else 0:Nat) at atKey
  simp only [literal en r]
  unfold sense
  by_cases m:k∈axes s
  · rw [ite_eq_left m] at atKey
    apply atKey.no (by omega)
    have hit:=Neck.member v d a m (.reg z)
    apply hit.ite
    · intro yes
      rw [yes]
      simp only [true_and]
      have tag:=fetch8Read (Y:=Y) a atKey (k:=18) (by decide)
      have u:=mk _ m
      rw [u] at tag
      have h : Fits b (((s.line.mark (s.line.desk.s.g.block k)).map dir).getD 0:Nat):=by
        rw [←u];exact Subtype.property _
      have q:=Reads.equal a tag (shifted a z (sn.down lt)) h (sn.down lt)
      cases e:s.line.mark (s.line.desk.s.g.block k) with
      | none=>simpa [e,dir,bit] using q
      | some o=>simpa [e,dir,bit] using q
    intro no
    simp [no,bit];exact .zero
  rw [ite_eq_right m] at atKey
  have x:Chrono.touched (event s.line i j r) k=false:=by
    change k∉s.line.desk.shelf.axes at m
    simp [Chrono.touched,event,m]
  simp only [x,Bool.false_eq_true,false_and,decide_false]
  exact atKey.yes .zero

#print axioms read
#print axioms detachments
end Fuse
end Flow
end WordRAM.Native.Consult.Track
