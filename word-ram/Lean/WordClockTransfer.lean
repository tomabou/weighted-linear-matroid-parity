
import WordClockIssue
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

open WordAudit.Clock (Cycle.Array Cycle.loc Cuts.pop)
open WordAudit.Clock
variable {names colorAt J:Nat→Nat} {xs:List Nat} {slot cut endAt win fail line arg:Nat}


variable {old:State b f}

variable {I:InputROM b f}


theorem transfer (sc:Scalars P) (C:Codec F f) (weights:Ix b→Word b) (H:File b)
    (L:CodeAt b miss pc win fail start prog)
    (s:Start prog u (pack B X miss) n) (room:Small b (n+24))
    (link:Linked X base p q)
    (space:Space (b:=b) X t N D₀ (n+24) p q)
    (w:Window X q line slot cut arg xs colorAt J names)
    (cap:Small b (Cycle.loc line xs.length)) (access:Access b q names xs) :
    ∃τ fee, Run C (env C u weights) prog (state C H (pack B X miss))
      (.step ⟨τ,H⟩) fee ∧ fee≤42 ∧ τ.pc.val=start ∧
      Moved C B X t N D₀ (n+24) base p q τ ∧
      Landed X τ p q line names (Cuts.pop xs colorAt J arg cut slot) := by
  have :=space.low;have:=space.apart;have:=space.high
  obtain ⟨σ,d,run,spend,h,a⟩:=proceed (N:=N) (D₀:=D₀) (t:=t) sc C weights H L.head L.loop s room
    (space.cap.down (by omega)) (L.yes.cap.down (Nat.le_add_right _ _))
    (L.no.cap.down (Nat.le_add_right _ _)) (by omega) link w cap
  obtain ⟨τ,j,exec,fee,atT,post,key⟩:=issue (I:=env C u weights) (H:=H) L h space w access a
  exact ⟨τ,_,run.append exec,by omega,atT,post,key⟩

theorem Moved.isolated (h:Moved C B X t N D₀ n base p q σ)
    (big:27≤base) (apart:base+len≤q) (cap:Small b q)
    (old:∀i,27≤i→Small b i→X.ix i=index τ i) :
    Isolated τ σ base len p := by
  refine ⟨h.zero,?_⟩
  intro i l r distinct
  have sm:=cap.down (show i≤q by omega)
  exact (h.high i (by omega) sm (by omega) (by omega) (by omega) (by omega)).trans
    (old _ (by omega) sm)

#print axioms transfer
end Reseat
end Repair
end WordRAM.FieldCPU
