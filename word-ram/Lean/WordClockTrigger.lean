import WordClockMounted
import WordPriceFlux
import WordCoupon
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



open Native.Alarm (Quote Ground Label ReadyClock)
open WordClockMin (role hgt o both)
open WordClockJump (active)
variable {sender:Nat} {lane side:Bool}



open WordAudit.Clock.Heap (Pins)
variable {tree:Bank x}


variable {g₀:Key}

open FiveScanFast (eventTree)
open WordAudit.Clock.Heap.Seed (Wired firstNode)
variable {pre tail:List Code} {z:Nat}

open WordAudit.Clock.Heap (mutableRoot)
variable {i' j' p' n' :Nat}
variable {s₀ s₁:FiveScanFast.Lane (task x)}

variable {v₀ v₃:Datum x} {υ:State b f}

open StencilPort (header)
variable {fuel:Nat} {H₀ H₁:File b}

variable {rows hitPc:Nat} {lhs rhs:Nat→Nat}


open Native.Low32.Salary.Roster.Journal.Meter
open WordClockMin (bid)
variable {dest alt:Nat}



/-- No-awake-pair on a live source trajectory is a real paid clock, not the
alternate (empty) exit of the machine. The statement supplies the bill and
actual source transition, not an externally chosen positive amount. -/
theorem quietPaid (v:Ready sc u x) (track:Tracked u x D) (busy:0<x.debt u)
    (off:x.line.desk.meet=none) (rest:x.line.desk.discover=none):
    ∃y E g r m, v.step=some y ∧ Debit v D y E g ∧ g.ticks=1 ∧
      WordAudit.Issued u x g D E r ∧ Actual sc u x y g m ∧
      reward D+2*m.hide.length≤reward E ∧
      Flux x y g (WordSize.now x-WordSize.now y) ∧ x.pre.time sc≠none:=by
  have none:x.line.next=none:=by simp [Frontline.next,off,rest]
  obtain ⟨z,L,bs,ts,path⟩:=WordAudit.start v track busy
  obtain ⟨ls,chain⟩:=WordOrbit.collect path
  cases chain with
  | stop _ hit=>
    obtain ⟨_,_,_,e⟩:=hit
    rw [off] at e
    contradiction
  | @cons _ _ _ y _ E _ g _ r _ m _ _ step debit issued act fee _ _=>
    have tick:g.ticks=1:=by
      cases debit.event with
      | edit h _=>rw [none] at h;contradiction
      | join h _ _ _=>rw [off] at h;contradiction
      | rise _ h=>rw [rest] at h;contradiction
      | pulse | release =>rfl
    exact ⟨y,E,g,r,m,step,debit,tick,issued,act,fee,WordSize.actualFlux debit,
      Origin.guaranteed debit (by omega)⟩

theorem chosenExact (tr:Debit v D y E g) (tick:g.ticks=1)
    (e:∃amount,Selected sc x.pre σ amount):
    Selected sc x.pre σ (-WordClockMin.o y) ∧
      x.pre.time sc=some (WordClockMin.o x.pre-WordClockMin.o y):=by
  obtain ⟨amount,s⟩:=e
  have a:WordClockMin.o y= -amount:=(Origin.chargedOrigin tr (by omega) s.1).1
  rw [a]
  have h: - -amount=amount:=by grind only
  have eq:WordClockMin.o x.pre- -amount=WordClockMin.o x.pre+amount:=by grind only
  rw [h,eq]
  exact ⟨s,s.1⟩
#print axioms quietPaid
#print axioms chosenExact
end Reseat
end Repair
end WordRAM.FieldCPU
