
import WordClockMoved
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

structure Access (b:Nat) (q:Nat) (names:Nat→Nat) (xs:List Nat) : Prop where
  low:∀i∈xs,q+3≤names i
  cap:∀i∈xs,Small b (names i+1)

structure CodeAt (b:Nat) (miss pc win fail start:Nat)
    (prog:List Code) : Prop where
  head:Site prog code miss pc
  loop:Lines b pc (Cycle.code pc win fail) prog
  yes:Lines b win (live start) prog
  no:Lines b fail (dead start) prog
  target:Small b start

theorem issue (L:CodeAt b miss pc win fail start prog)
    (h:Armed C B X t N D₀ n base p q σ)
    (space:Space (b:=b) X t N D₀ n p q)
    (w:Window X q line slot cut arg xs colorAt J names)
    (access:Access b q names xs)
    (pick:Cycle.result σ line win fail names (Cuts.pop xs colorAt J arg cut slot)) :
    ∃τ fee, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) fee ∧ fee≤6 ∧
      τ.pc.val=start ∧ Moved C B X t N D₀ n base p q τ ∧
      Landed X τ p q line names (Cuts.pop xs colorAt J arg cut slot) := by
  have lp:=space.low
  have lq:=space.apart
  have cap:=space.cap
  cases hit:Cuts.pop xs colorAt J arg cut slot with
  | none=>
    rw [hit] at pick
    obtain ⟨τ,run,z,c,zero,kept⟩:=exhaust (C:=C) (I:=I) (H:=H) (q:=q)
      L.no pick lp (cap.down (by omega)) L.target h.ptr h.zero
    refine ⟨τ,_,run,by decide,z,h.moved space c (by omega) ?_ ?_ ?_,zero⟩
    all_goals rw [kept _ (cap.down (by omega)) (by omega) (by omega)]
    all_goals exact h.parked.low _ (cap.down (by omega)) (by omega)
  | some pair=>
    obtain ⟨i,j⟩:=pair
    rw [hit] at pick
    obtain ⟨z,next,addr⟩:=pick
    obtain ⟨ord,mem⟩:=(boundPop hit).resolve_right (Nat.not_lt_of_ge w.bound)
    have hd:=access.low i mem
    have sm:=access.cap i mem
    obtain ⟨τ,run,pos,c,unchanged,a',b',d'⟩:=refresh (C:=C) (I:=I) (H:=H)
      L.yes z lp (by omega) hd sm L.target h.ptr h.right h.advance addr
    rw [h.high p lp (cap.down (by omega))] at unchanged
    rw [h.high _ (by omega) (sm.down (by omega))] at a'
    rw [h.high _ (by omega) sm] at d'
    rw [next] at b'
    refine ⟨τ,_,run,by decide,pos,h.moved space c ?_ ?_ ?_ ?_,unchanged,d',a',b'⟩
    · rw [unchanged];exact space.values _
    · rw [d'];exact space.values _
    · rw [a'];exact space.values _
    rw [b']
    have val:=space.values (q+3)
    rw [w.mark] at val
    unfold Cycle.loc at *
    omega

#print axioms issue
end Reseat
end Repair
end WordRAM.FieldCPU
