import WordGiftNames
import WordGiftSpot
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

def row (s : Frontline F P) (r : Nat):=if r∈s.desk.shelf.rows then s.desk.vacant else s.desk.vacant+1
def col (s : Frontline F P) (r : Nat):=if r∈s.desk.shelf.rows then s.desk.vacant+1 else s.desk.vacant

def cell (s : Frontline F P) (i j : Nat):=s.desk.indexedFork i j
def card (s : Frontline F P) (i j : Nat) :=
  s.desk.tag (cell s i j) s.desk.vacant (s.desk.vacant+1)
def revAt (s : Frontline F P) (r : Nat) := decide (r∉s.desk.shelf.rows)
def plan (s : Frontline F P) (i j r : Nat) :=
  Plan.attach (revAt s r) (card s i j).inside r (s.desk.s.mouth (cell s i j)) (row s r) (col s r)
def priceAt (s : Frontline F P) (i j : Nat) := Evict.donors s.desk s.mark (cell s i j)
def event (s : Frontline F P) (i j r : Nat) : Birth F P:=
  ⟨s.desk,cell s i j,s.desk.vacant,s.desk.vacant+1,r⟩

theorem hosted (a : arc src i j=.fuse) :
    src.joining i j=latch src (cell src i j) src.desk.vacant (src.desk.vacant+1):=by
  unfold arc at a
  rw [←Frontline.sameFuse,Frontline.fuseAt]
  simp only [a];rfl

theorem implanted (st : src.desk.s.before (cell src i j)=some r) :
    birth src.desk.shelf (card src i j)=plan src i j r:=by
  have e:(card src i j).stem=some r:=st
  unfold birth plan
  rw [e]
  by_cases h:r∈src.desk.shelf.rows
  · simp [h,revAt,row,col];exact ⟨rfl,rfl,rfl⟩
  simp [h,revAt,row,col];exact ⟨rfl,rfl,rfl⟩

theorem shapes (a : arc src i j=.fuse) (st : src.desk.s.before (cell src i j)=some r) :
    let x:=src.desk.shelf
    let y:=(src.joining i j).desk.shelf
    y.rows=x.B++row src r::x.D ∧ y.cols=x.N++col src r::x.E:=by
  rw [hosted a]
  have e:(card src i j).stem=some r:=st
  change (src.desk.shelf.applyClip (card src i j)).rows=_ ∧
    (src.desk.shelf.applyClip (card src i j)).cols=_
  rw [Shelf.applyClip,e]
  by_cases m:r∈src.desk.shelf.rows <;> simp [m,row,col] <;> exact ⟨rfl,rfl⟩

theorem addition (a : arc s.line i j=.fuse) (st : s.line.desk.s.before (cell s.line i j)=some r):
    fresh s (target s i j)=[row s.line r,col s.line r]:=by
  let A:=s.line.desk.shelf
  have fr:=s.line.desk.fresh (cell s.line i j)
  have ht : s.line.desk.vacant∉axes s:=fr.1
  have hd : s.line.desk.vacant+1∉axes s:=fr.2.1
  have gone (ys:List Nat) (e:ys⊆axes s): ys.filter (fun i=>i∉axes s)=[]:=by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k m
    obtain ⟨v,p⟩:=List.mem_filter.mp m
    exact (_root_.of_decide_eq_true p : k∉axes s) (e v)
  have b₀:=gone A.B (fun _ m=>List.mem_append_left _ (List.mem_append_left _ m))
  have d₀:=gone A.D (fun _ m=>List.mem_append_left _ (List.mem_append_right _ m))
  have n₀:=gone A.N (fun _ m=>List.mem_append_right _ (List.mem_append_left _ m))
  have e₀:=gone A.E (fun _ m=>List.mem_append_right _ (List.mem_append_right _ m))
  obtain ⟨x,y⟩:=shapes a st
  unfold fresh
  change ((s.line.joining i j).desk.shelf.rows++(s.line.joining i j).desk.shelf.cols).filter _=_
  rw [x,y]
  dsimp only [A] at b₀ d₀ n₀ e₀
  simp only [List.filter_append,List.filter_cons,b₀,d₀,n₀,e₀]
  by_cases c:r∈s.line.desk.shelf.rows <;>simp [row,col,c,ht,hd]


def next (s : Sheet F P) (i j : Nat) (name : Nat→Nat) (top : Nat) :=
  WordOrbit.Address.advance s (target s i j) name top

theorem slots (a : arc s.line i j=.fuse) (st : s.line.desk.s.before (cell s.line i j)=some r)
    (name : Nat→Nat) (top : Nat):
    next s i j name top (row s.line r)=top ∧ next s i j name top (col s.line r)=top+1:=by
  have e:=addition a st
  have fr:=s.line.desk.fresh (cell s.line i j)
  have ht : s.line.desk.vacant∉axes s:=fr.1
  have hd : s.line.desk.vacant+1∉axes s:=fr.2.1
  unfold next WordOrbit.Address.advance
  rw [e]
  by_cases c:r∈s.line.desk.shelf.rows <;>
    simp [row,col,c,ht,hd]

#print axioms slots
#print axioms addition

end Fuse
end Flow
end WordRAM.Native.Consult.Track
