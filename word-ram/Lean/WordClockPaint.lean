
import WordClockSlide
import WordClockCursor
namespace WordRAM.FieldCPU
open Lean.Grind Ordinary Native ParityCode ParityPrice ForestLine.Executable
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative WordRelative.Source
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open FiveStore (Op)
open WordOrbit.Address (advance fresh)
open RollKernel (Recipe)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f k top allowance renew j reads : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {weights : Ix b→ Word b} {prog : List Code}
  {S T : FiveStore.Store F} {es : List (Op F)} {name : Nat→Nat}
  {a : Recipe .rect (2*k) (4*k+1)} {tab : TensorBlocks.Table}
  {x y : Sheet F P} {D E : PortLedger.Record} {v : Ready sc u x}
  {g : Bill} {r : WordAudit.Tick F P} {m : Slip} {δ : ParityPrice.Lex P}
  {s : Machine b f} {inv : Invoice F P} {ls : List (Invoice F P)} {c : Cursor sc u}


variable {L : Layout F P b f} {tax : Nat}





open FiveIndexCost (depth)

variable {R w : Nat}



namespace Repair
open WordClockMin (task pair)
open WordAudit.Clock.Heap (Route Sound Touched Isolated Replaced fromLeaf owner words headKey item)
open WordAudit.Clock.Cap (Engine)
open WordRAM.Native.Probe (index)
open WordClockTrace (Key path repair)
open FiveScanTree (Tree pop Good model)
open FiveScan (walk earlier lookup Listed)

variable {post ret:Machine b f→Prop} {pc q start stop base len N n h d : Nat}
  {σ τ : State b f} {H : File b} {V:Store} {M:Nat→Int} {K:Nat} {dec:Coord→Option Nat}

variable {t:Bank x} {inv:Bank x→Machine b f→Prop}
  {out:Option Key→Machine b f→Prop}



open Native.Consult (Header Display Saved first second orientedCell testCell exitPC reloaded reload)
open RollCode (Tape pack)
open Native.Probe (Lines oriented)
open StencilRelink (Buffer Frame)
variable {B:Ctrl F P} {X Y:Tape F} {D₀ retPc miss gate done p i :Nat}


namespace Reseat
open StencilCode ParityMachine
open RollCode (setI)
variable {Z:Tape F} {v₁ v₂ p₀ rPtr stopPtr color:Nat}


variable {t:TensorBlocks.Table} {u₀:Nat}


open Native.Probe (set set_ok set_index setpc nextpc)
open WordAudit.Clock.Merge (value inside ptr)
variable {I:InputROM b f} {dest source r s₀ h₀ col:Nat}

theorem copyAt (σ:State b f) (a:index σ dest=p) (g:index σ source=q) :
    dispatch C I.data σ (.mov (.ptr dest) (.ptr source))=
      .step (set σ p (index σ q)):=by
  change Next.step (si σ (.ptr dest) (labelAt σ (.ptr source)))=_
  rw [value,g]
  unfold Probe.set si
  rw [ptr,a];rfl

theorem saveAt (σ:State b f) (a:index σ dest=p) (g:index σ source=q) :
    dispatch C I.data σ (.mov (.ptr dest) (.reg source))=
      .step (set σ p q):=by
  change Next.step (si σ (.ptr dest) (index σ source))=_
  rw [g]
  unfold Probe.set si
  rw [ptr,a];rfl

def live (back:Nat) : List Code := [
  .ordinary (.mov (.ptr 17) (.ptr 7)),
  .ordinary (.mov (.ptr 18) (.reg 6)),
  .ordinary (.inc (.reg 7) (.reg 7)),
  .ordinary (.inc (.reg 3) (.reg 3)),
  .ordinary (.mov (.ptr 3) (.ptr 7)),
  .ordinary (.jump back)]

def dead (back:Nat) : List Code := [
  .ordinary (.dec (.reg 3) (.reg 3)),
  .ordinary (.mov (.ptr 3) (.reg 2)),
  .ordinary (.jump back)]

structure Change (σ τ:State b f) (p q:Nat) : Prop where
  stay:∀i,Small b i→i≠3→i≠7→i≠p→i≠p+2→i≠q+1→i≠q+2→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem exhaust (L:Lines b pc (dead start) prog) (pos:σ.pc.val=pc)
    (large:27≤p) (fit:Small b p) (low:Small b start)
    (three:index σ 3=p+1) (zero:index σ 2=0) :
    ∃τ, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 3 ∧ τ.pc.val=start ∧
      Change σ τ p q ∧ index τ p=0 ∧
      ∀i,Small b i→9<i→i≠p→index τ i=index σ i := by
  have small:Small b (pc+3):=L.cap
  let u:=set σ 3 p
  let v:=set u p 0
  have p₁:u.pc.val=pc+1:=setpc pos (small.down (by omega))
  have p₂:v.pc.val=pc+2:=setpc p₁ (small.down (by omega))
  have a:dispatch C I.data σ (.dec (.reg 3) (.reg 3))=.step u:=by
    change Next.step (set σ 3 (index σ 3-1))=_
    rw [three];rfl
  have k:index u 2=0:=(set_index (fit.down (by omega)) (fit.down (by omega)) (by decide)).trans zero
  have g:index u 3=p:=set_ok fit
  have run:Run C I prog ⟨σ,H⟩ (.step ⟨go v start,H⟩) 3:=
    .more (L.issue (i:=0) (show 0<3 by decide) pos rfl a)
    (.more (L.issue (i:=1) (show 1<3 by decide) p₁ rfl (saveAt (I:=I) u g k))
      (.one (L.issue (i:=2) (op:=.jump start) (show 2<3 by decide) p₂ rfl rfl)))
  refine ⟨_,run,idx_eq low,⟨?_,rfl,rfl⟩,set_ok small_zero,?_⟩
  · intro j h small₁ _ notp _ _ _
    exact (set_index h fit notp).trans (set_index h (fit.down (by omega)) small₁)
  intro j h _ notp
  exact (set_index h fit notp).trans (set_index h (fit.down (by omega)) (by omega))

#print axioms exhaust
end Reseat
end Repair
end WordRAM.FieldCPU
