import WordGiftRotate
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


def renew (p resume : Nat) :=
  forks (p+5) resume (p+15) resume resume ++ (rotate .blk resume ++ rotate .hit resume)

theorem renewLength : (renew p resume).length=25:=rfl

theorem Prepared.flags (z : Prepared T inp sc s name S X H G n top Q V M D₀ m K i j)
    (m : Tint.Model H.main (physical inp.n) s.line.desk) (size : Small b 66) :
    Flags G.main (physical inp.n) s.line.desk:=by
  refine ⟨z.live.rows,z.live.live,z.wire,liftRole m ?_⟩
  intro p l u
  exact z.pages 8 (size.down (by decide)) p (size.down (by omega)) (by omega)

theorem refresh (z : Prepared T inp sc s name S X H G n top Q V M D₀ m K i j)
    (role : Tint.Model H.main (physical inp.n) s.line.desk)
    (meet : s.line.desk.meet=some (i,j)) (same : s.line.desk.ancestorAt i=s.line.desk.ancestorAt j)
    (direct : arc s.line i j ≠ .fuse)
    (carry : Hold G J) (sz : Small b (physical inp.n))
    (loc : Lines b p (renew p resume) prog)
    (len : index σ 1=physical inp.n) :
    ∃L t,Run C I prog (atPC σ J p) (.step (atPC σ L resume)) t ∧ t≤45+rotateFee (physical inp.n) ∧
      Persist J L ∧ Flags L.main (physical inp.n) (target s i j).line.desk:=by
  have live:=z.live.en.reached.authorized.1.state.mounted.st.armed.ready.live
  have act:=code live meet same
  dsimp only at act
  obtain ⟨loc₀,m⟩:=Sweep.split loc
  obtain ⟨left,right⟩:=Sweep.split m
  have c:=carry.keep z.act.const
  have g : Flags J.main (physical inp.n) s.line.desk:=by
    rw [carry.main];exact z.flags role c.space
  have small : ∀x,s.line.desk.s.g.role x=.plus→x∈s.line.desk.shelf.axes ∧ x<physical inp.n:=
    fun x m=>⟨live.live m,(WordOrbit.Packed.high z.live.en.legal z.live.en.reached).2 _ (live.live m)⟩
  obtain ⟨t,go,fee⟩:=splitAt (C:=C) (I:=I) (σ:=σ) loc₀
    (takeReg carry z.act.route (by decide)) c
  simp only [target,Sheet.next]
  rcases act with h|h|h|h|h <;> rw [h.1] at go
  · exact False.elim (direct h.2)
  · have a : arc s.line i j=response true i j:=h.2
    obtain ⟨send,_,_⟩:=motion z.live meet same a
    obtain ⟨L,u,op,bill,pr,flags⟩:=rotated (C:=C) (I:=I) (p:=p+5) left g c len sz
      (takeReg carry z.act.left (by decide)) (by decide) send small j
    rw [acting a]
    exact ⟨L,_,go.append op,by omega,pr,flags⟩
  · have a : arc s.line i j=response false i j:=h.2
    rw [acting a]
    exact ⟨J,t,go,by omega,.refl,g.rows,g.active,g.gate,g.role⟩
  · have a : arc s.line i j=response true j i:=h.2
    obtain ⟨send,_,_⟩:=motion z.live meet same a
    obtain ⟨L,u,op,bill,pr,flags⟩:=rotated (C:=C) (I:=I) (p:=p+15) right g c len sz
      (takeReg carry z.act.right (by decide)) (by decide) send small i
    rw [acting a]
    exact ⟨L,_,go.append op,by omega,pr,flags⟩
  have a : arc s.line i j=response false j i:=h.2
  rw [acting a]
  exact ⟨J,t,go,by omega,.refl,g.rows,g.active,g.gate,g.role⟩

#print axioms refresh
end Flow
end WordRAM.Native.Consult.Track
