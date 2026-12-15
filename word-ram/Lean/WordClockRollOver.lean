import WordClockSpan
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

theorem Span.later (a:Span b tree base len) (sc:Scalars P):Span b (advanceTree tree) base len:=
  ⟨a.lo,(advanceWords sc _).trans a.size,a.cap⟩

theorem Archive.roll (ar:Archive sc u x dec N V M name base len n σ tree)
    (a:Span b tree base len)
    (own:p=owner (pair sc x) tree base)
    (pick:item (pair sc x) tree=some ((i,j),s₀))
    (h:Folder sc u x dec N V M name base len n σ p i j s₀)
    (up:n≤n')
    (sh:Shift σ τ base len p)
    (original:∀i,27≤i→Small b i→X.ix i=index σ i)
    (land:Landed X τ p (p+len) h.line h.names (Cuts.pop h.xs h.colorAt h.J h.arg h.cut h.slot))
    (pin:Pins τ υ tree base):
    Archive sc u x dec N V M name base len n' υ (advanceTree tree) := by
  have leaf:=picked sc tree base
  rw [←own,pick] at leaf
  have shift: Pins τ υ (advanceTree tree) base:=by
    unfold advanceTree Pins
    rw [←senderOrder sc,Heap.sameRoots];exact pin
  intro ap ai aj az valid
  refine Archive.pinned (σ:=τ) ?_ (a.later sc) shift valid
  intro p' i' j' s' fresh
  rcases ancestor sc fresh with r|r
  · obtain ⟨other⟩:=ar r.1
    exact other.keep (sh.rest a leaf r.1 (fun e=>r.2 (e.trans own))) up
  have eq:=r.2
  rw [Heap.replace,pick,Option.bind_some] at eq
  have atP:=r.1.trans own.symm
  subst p'
  have step:=follows h.suffix h.jumps h.win.bound
  cases ep:Cuts.pop h.xs h.colorAt h.J h.arg h.cut h.slot with
  | none =>
    rw [ep] at step
    change FiveScanFast.step (task x) s₀=none at step
    rw [step] at eq
    contradiction
  | some u' =>
    obtain ⟨v,l⟩:=u'
    rw [ep] at step land
    obtain ⟨s,next,follow⟩:=step
    rw [next] at eq
    cases eq
    obtain ⟨_,mem⟩:=(boundPop ep).resolve_right (Nat.not_lt_of_ge h.win.bound)
    obtain ⟨_,_,right,newAt⟩:=land
    have cap:=(h.active.cap _ mem).down (Nat.le_add_right _ 1)
    have low:=h.big _ mem
    have:=a.lo
    exact h.move (sh.here a leaf) up mem (right.trans (original _ (by omega) cap)) newAt follow

#print axioms Archive.roll
end Reseat
end Repair
end WordRAM.FieldCPU

