import WordReleaseRootBind
import WordGrowRoute
import WordReleaseArchive
import WordReleaseAxis
import WordReleaseDebit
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

def physicalAt (i:Nat):Expr:=.load .gram (lit 27) (lit 13) (slot i)
def cutFeed:Feed:=⟨physicalAt 1,physicalAt 2,.zero,.reg .labels⟩

def side:Expr:=fetch8 14 (slot 3)
def freshBlock:Expr:=.add (fetch8 0 (slot 5)) (.reg .scale)
def freshHigh:Expr:=.load .gram (lit 13) .zero (lit 6)
def growFeed:Feed:=⟨.test side (physicalAt 3) (physicalAt 6),
  .test side (physicalAt 6) (physicalAt 3),freshBlock,.test side (.reg .labels) .zero⟩
def hot:Expr:=.add (slot 0) (.mul (.reg .scale) (.load .gram (lit 5) .zero (lit 9)))

def rigLen (T:TensorBlocks.Table):Nat:=WordAudit.Foreign.Weave.width (installRig (header T))+(43+2)
def paint (job:Job):=WordField.Painter.cmd job.mode
def arrive (T:TensorBlocks.Table) (job:Job):=blockCmd T job.rev job.border
def armLen (a:Recipe .rect (2*k) (4*k+1)) (job:Job):Nat:=
  StencilCode.size (paint job)+1+(StencilCode.size (arrive a.tab job)+1+(StencilCode.size (StencilEdit.cmd a .rank)+1))
def armAt (a:Recipe .rect (2*k) (4*k+1)) (job:Job) (p ret:Nat):List Code:=
  let q:=p+(StencilCode.size (paint job)+1)
  let r:=q+(StencilCode.size (arrive a.tab job)+1)
  FieldCPU.place (paint job) p q ++ (FieldCPU.place (arrive a.tab job) q r ++ FieldCPU.place (StencilEdit.cmd a .rank) r ret)

def rimLen (a:Recipe .rect (2*k) (4*k+1)) (side:Bool):Nat:=5+(StencilCode.size (StencilEdit.cmd a (.retire side))+1)
def rimAt (a:Recipe .rect (2*k) (4*k+1)) (side:Bool) (p ret:Nat):List Code:=
  seek p 20 (physicalAt 7) ++ FieldCPU.place (StencilEdit.cmd a (.retire side)) (p+5) ret

def cutAt (a:Recipe .rect (2*k) (4*k+1)) (p ret:Nat):List Code:=
  let t:=p+rigLen a.tab
  let q:=t+armLen a .release
  let r:=q+rimLen a false
  RootBind.body a.tab p cutFeed .zero t t ++
    (armAt a .release t q ++ (rimAt a false q r ++ rimAt a true r ret))
def growAt (a:Recipe .rect (2*k) (4*k+1)) (p ret:Nat):List Code:=
  let q:=p+2+rigLen a.tab
  let r:=q+armLen a (.attach true)
  [.branch hot .zero (p+2),.ordinary (.jump ret)] ++
    (Bind.body a.tab (p+2) growFeed freshHigh q r ++
      (armAt a (.attach true) q ret ++ armAt a (.attach false) r ret))

def cutLen (a:Recipe .rect (2*k) (4*k+1)):Nat:=
  rigLen a.tab+(armLen a .release+(rimLen a false+rimLen a true))
def growLen (a:Recipe .rect (2*k) (4*k+1)):Nat:=
  2+(rigLen a.tab+(armLen a (.attach true)+armLen a (.attach false)))

theorem armSpan (a:Recipe .rect (2*k) (4*k+1)) (j:Job) (p ret:Nat):
    (armAt a j p ret).length=armLen a j:=by
  simp only [armAt,List.length_append,placedLength,armLen]
theorem rimSpan (a:Recipe .rect (2*k) (4*k+1)) (s:Bool) (p ret:Nat):
    (rimAt a s p ret).length=rimLen a s:=by
  rw [rimAt,List.length_append,placedLength];rfl
theorem cutRigSpan (T:TensorBlocks.Table) (p q r:Nat):
    (RootBind.body T p cutFeed .zero q r).length=rigLen T:=by
  rw [RootBind.body,List.length_append,List.length_append,WordAudit.Foreign.Weave.span,RootBind.span];rfl
theorem growRigSpan (T:TensorBlocks.Table) (p q r:Nat):
    (Bind.body T p growFeed freshHigh q r).length=rigLen T:=by
  rw [Bind.body,List.length_append,List.length_append,WordAudit.Foreign.Weave.span,Bind.span];rfl
theorem cutSpan (a:Recipe .rect (2*k) (4*k+1)) (p ret:Nat):(cutAt a p ret).length=cutLen a:=by
  simp only [cutAt,List.length_append,cutRigSpan,armSpan,rimSpan,cutLen]
theorem growSpan (a:Recipe .rect (2*k) (4*k+1)) (p ret:Nat):(growAt a p ret).length=growLen a:=by
  simp only [growAt,List.length_append,growRigSpan,armSpan,growLen];rfl

theorem armSite {j:Job} (whereAt:Region prog p (armAt a j p ret)) (cap:prog.length≤n):
    ∃q r,Site prog (paint j) p q ∧ Site prog (arrive a.tab j) q r ∧
      Site prog (StencilEdit.cmd a .rank) r ret ∧ q≤n ∧ r≤n:=by
  unfold armAt at whereAt
  obtain ⟨ep,rem⟩:=whereAt.part (congrArg (Nat.add _) (placedLength _ _ _))
  obtain ⟨eq,er⟩:=rem.part (congrArg (Nat.add _) (placedLength _ _ _))
  exact ⟨_,_,ep.site,eq.site,er.site,eq.low cap,er.low cap⟩


theorem askSlot (c:Const H.env) (small:i≤7) (m:get H.main .gram 27 31 i=j):Ask H (slot i) j:=by
  intro G f
  have k:=f.keep c
  rw [f.main,←m]
  refine ⟨_,.load (k.literal _ (by decide)) (k.literal _ (by decide)) (k.literal _ (by omega)),?_⟩
  have h:∀i:Nat,i≤7→1+2*(i:Int).natAbs=Tint.load (lit i):=by decide
  rw [WordAudit.Schur.Scratch.slot,Tint.load,←h i small]
  rw [show Tint.load (lit 27)=55 by decide,show Tint.load (lit 31)=63 by decide]
  exact Nat.le_refl _

theorem askPhysical (c:Const H.env) (a:Alias H.main src name)
    (small:i≤7) (m:get H.main .gram 27 31 i=j) (live:j∈src.desk.shelf.axes):Ask H (physicalAt i) (name j):=by
  intro G f
  have k:=f.keep c
  obtain ⟨_,r,h⟩:=askSlot c small m G f
  rw [f.main] at r ⊢
  rw [←a.fwd j live]
  refine ⟨_,.load (k.literal _ (by decide)) (k.literal _ (by decide)) r,?_⟩
  rw [physicalAt,Tint.load,show Tint.load (lit 27)=55 by decide,show Tint.load (lit 13)=27 by decide]
  omega

theorem askCut (c:Const H.env) (a:Alias H.main src name)
    (r:get H.main .gram 27 31 1=i) (s:get H.main .gram 27 31 2=j)
    (pivot:src.desk.shelf.M i j≠0) (sp:src.desk.shelf.Sparse):
    Values H (name i) (name j) 0 false cutFeed:=by
  obtain ⟨r₀,s₀⟩:=sp.2 _ _ pivot
  exact ⟨askPhysical c a (by decide) r (List.mem_append_left _ r₀),
    askPhysical c a (by decide) s (List.mem_append_right _ s₀),fun _ _=>Reads.zero,
    fun _ f=>Reads.reg (f.keep c).one⟩

theorem askHot (c:Const H.env) (prior:get H.main .gram 27 31 0=i) (after:get H.main .gram 5 0 9=j)
    (si:Small b i) (sj:Small b j) (change:i=j+(if rev then 0 else 1)):
    Ask H hot (if rev then 0 else 1):=by
  intro G f
  have cfg:=f.keep c
  have last:Reads G.main G.env (.load .gram (lit 5) .zero (lit 9)) j:=by
    rw [f.main,←after]
    exact ⟨_,.load (cfg.literal _ (by decide)) .zero (cfg.literal _ (by decide)),by decide⟩
  have h:=Reads.diff cfg (askSlot c (by decide) prior G f) last si sj
  rw [show (i:Int)-j=↑(if rev then 0 else 1:Nat) by omega] at h
  exact h

#print axioms cutSpan
#print axioms growSpan
#print axioms armSite
#print axioms askCut
#print axioms askHot
end Wire
end Fuse
end Flow
end WordRAM.Native.Consult.Track
