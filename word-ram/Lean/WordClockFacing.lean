import WordClockAwake
import WordClockReceiptHit
import WordFieldCapFlag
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

def recovery (pc alt:Nat):List Code:=
  wakeUp++[.ordinary (.le (.reg 31) (.reg 10) alt)]++
  cappedCode++[.ordinary (.jump (pc+16)),.ordinary (.lit (.reg 31) 0)]++offerCode

structure RouteTo (b done alt:Nat) (prog:List Code):Prop where
  wake:Lines b done wakeUp prog
  branch:Lines b (done+7) [.ordinary (.le (.reg 31) (.reg 10) alt)] prog
  cap:Lines b (done+8) cappedCode prog
  join:Lines b (done+11) [.ordinary (.jump (done+16))] prog
  clear:Lines b (done+12) [.ordinary (.lit (.reg 31) 0)] prog
  early:Lines b (done+13) offerCode prog
  bound:Small b (done+16)
  alternate:Small b alt

theorem routes (a:At done (recovery done alt) prog) (small:Small b (done+16)) (other:Small b alt):
    RouteTo b done alt prog:=by
  have eq:recovery done alt=
      wakeUp++([Code.ordinary (.le (.reg 31) (.reg 10) alt)]++
        (cappedCode++([Code.ordinary (.jump (done+16))]++
          ([Code.ordinary (.lit (.reg 31) 0)]++offerCode)))):=rfl
  rw [eq] at a
  have l:=a.split (n:=7) rfl
  have m:=l.2.split (n:=1) rfl
  have r:=m.2.split (n:=3) rfl
  have t:=r.2.split (n:=1) rfl
  have v:=t.2.split (n:=1) rfl
  exact ⟨l.1.lines (n:=7) rfl (small.down (by omega)),
    m.1.lines (n:=1) rfl (small.down (by omega)),
    r.1.lines (n:=3) rfl (small.down (by omega)),
    t.1.lines (n:=1) rfl (small.down (by omega)),
    v.1.lines (n:=1) rfl (small.down (by omega)),
    v.2.lines (n:=3) rfl small, small,other⟩

structure Facing (C:Codec F f) (B:Ctrl F P) (T:TensorBlocks.Table)
    (N D:Nat) (X:Tape F) (τ:State b f) : Prop where
  pins:∀i,Small b i→Arena.pinned T N D X i→index τ i=X.ix i
  data:τ.data=fun a=>C.enc (X.mem a.val)
  out:τ.out=B.result.map (row b)

theorem Awake.facing (h:Awake σ τ) (before:Parked C B X t N D₀ n σ)
    (high:31<X.ix (header t+1)):Facing C B t N D₀ X τ:=by
  refine ⟨?_,h.data.trans before.data,h.out.trans before.out⟩
  intro i sm pin
  by_cases a:2≤i∧i<7
  · exact (h.saved _ a.1 a.2).trans (before.saved _ a.1 a.2)
  by_cases b:i=9
  · subst i;exact h.count.trans before.count
  have hi:31<header t:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have e:=pin;unfold Arena.pinned at e
  exact (h.kept i sm (by omega)).trans (before.fixed _ sm (by omega) pin)

theorem Facing.shift (v:Facing C B t N D₀ X σ)
    (h:31<X.ix (header t+1)) (same:∀i,Small b i→(i≤9∨31<i)→index τ i=index σ i)
    (data:τ.data=σ.data) (out:τ.out=σ.out):Facing C B t N D₀ X τ:=by
  refine ⟨?_,data.trans v.data,out.trans v.out⟩
  intro i sm pin
  have hi:31<header t:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  exact (same i sm (by unfold Arena.pinned at pin;omega)).trans (v.pins i sm pin)

theorem Facing.finish (v:Facing C B t N D₀ X σ) (size:Arena.Low σ n):
    Arena.Shown C B t N D₀ X σ n:=⟨v.pins,v.data,v.out,fun i _=>size (idx b i)⟩

theorem receipt_through (r:Large.receipt sc u x σ dec N V M)
    (same:∀i,28≤i→i≤31→index τ i=index σ i):
    Large.receipt sc u x τ dec N V M:=by
  unfold Large.receipt at r ⊢
  rw [same 31 (by decide) (by decide),same 30 (by decide) (by decide),
    same 28 (by decide) (by decide),same 29 (by decide) (by decide)]
  exact r

#print axioms receipt_through
#print axioms routes
end Reseat
end Repair
end WordRAM.FieldCPU

