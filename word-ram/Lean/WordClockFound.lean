import WordClockExhausted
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


theorem RouteTo.found {N':Nat}
    (L:RouteTo b done alt prog)
    (site:Lines b pc [.ordinary (.jump (done+12))] prog)
    (start:σ.pc.val=pc) (orig:Facing C B t N' D₀ X σ)
    (ok:Ready sc u x) (won:(FiveScan.run (task x)).winner=some g₀)
    (reg:Virtual.StateOf H V M rows R w K lhs rhs N) (hit:atReg H.env .hit rows)
    (space:Small b 31) (high:31<X.ix (header t+1))
    (root:index σ 27=base) (lo:31<base) (head:base<index σ base)
    (ad:Cap.Offer sc u x σ dec N (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs)
      (index σ base) (index σ base+1) (pair sc x g₀)):
    ∃ τ J,Run C I prog ⟨σ,H⟩ (.step ⟨τ,J⟩) 8 ∧
      Dispatch sc u x H ⟨τ,J⟩ dec N rows R w K V M lhs rhs done alt ∧
      Facing C B t N' D₀ X τ ∧ (∀i,31<i→Small b i→index τ i=index σ i):=by
  let v:=go σ (done+12)
  let υ:=Probe.set v 31 0
  have start':v.pc.val=done+12:=idx_eq (L.bound.down (by omega))
  have start'':υ.pc.val=done+13:=Probe.setpc start' (L.bound.down (by omega))
  have e:Native.Tick C I prog ⟨σ,H⟩ (.step ⟨v,H⟩) 1:=
    site.issue (i:=0) (op:=.jump (done+12)) (show 0<1 by decide) start rfl rfl
  have f:Native.Tick C I prog ⟨v,H⟩ (.step ⟨υ,H⟩) 1:=
    L.clear.issue (i:=0) (op:=.lit (.reg 31) 0) (show 0<1 by decide) start' rfl rfl
  have same (i:Nat) (sm:Small b i) (ne:i≠31):index υ i=index σ i:=
    Probe.set_index sm space ne
  have clear:index υ 31=0:=Probe.set_ok small_zero
  have root':index υ 27=base:=(same _ (space.down (by decide)) (by decide)).trans root
  have small:Small b base:=ad.fit₁.down (by omega)
  have here:=same _ small (by omega)
  have ad':Cap.Offer sc u x υ dec N (Virtual.vector V lhs rhs) (Virtual.prices M lhs rhs)
      (index υ base) (index υ base+1) (pair sc x g₀):=by
    rw [here]
    obtain ⟨X,Y,q,r,h⟩:=ad.content
    refine ⟨ad.leg₁,ad.leg₂,ad.fit₁,ad.fit₂,X,Y,q,?_,?_⟩
    · rw [same _ ad.fit₁ (by omega)];exact r
    rw [same _ ad.fit₂ (by omega)];exact h
  have front:=orig.shift (τ:=υ) high (fun i sm g=>same _ sm (by omega)) rfl rfl
  obtain ⟨τ,J,w,pos,p⟩:=wireHit (C:=C) (I:=I) L.early start'' reg hit root' (by omega)
    (by rw [here];exact head) ad'
  obtain ⟨time,strict⟩:=hitReceipt ok won
  have sel:Selected sc x τ (pair sc x g₀):=by
    refine ⟨time,?_⟩
    rw [won]
    exact ⟨(p.kept _ space (by decide) (by decide)).trans clear,rfl,strict⟩
  exact ⟨τ,J,.more e (.more f w),.inr ⟨pos,_,_,sel,p⟩,p.facing front high,
    fun i g sm=>(p.kept _ sm (by omega) (by omega)).trans (same _ sm (by omega))⟩

#print axioms RouteTo.found
end Reseat
end Repair
end WordRAM.FieldCPU

