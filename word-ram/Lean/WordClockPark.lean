import WordClockCrew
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

open Arena (Shown liftTape)

def shelter := block park

theorem parkedCode (C:Codec F f) (sc:Scalars P) (weights:Ix b→Word b) (H:File b)
    (site:Site prog shelter pc z)
    (state:Arena.Shown C B t N D₀ X σ n)
    (pos:σ.pc.val=pc)
    (init:Start prog u (pack B X pc) n)
    (buf:Buffer t S N w D₀ X) (cap:Small b (n+8))
    (space:z+125≤n) (room:28≤n)
    (min:28≤X.ix (header t+1)) (fst:index σ 27=base):
    ∃ τ cost,Run C (env C u weights) prog ⟨σ,H⟩ (.step ⟨τ,H⟩) cost ∧ cost≤9 ∧
      τ.pc.val=z ∧ Parked C B X t N D₀ (n+8) τ ∧ index τ 15=base ∧ index τ 2=0 ∧
      index τ 8=index σ 8 ∧ (∀i,27≤i→Small b i→index τ i=index σ i):=by
  obtain ⟨same,start,storage⟩:=Arena.unpack state pos init buf
  obtain ⟨front,back,rfl,rfl⟩:=site
  have eq:Runs shelter (liftTape X σ) (StencilCode.after (liftTape X σ) park) 8:=straight _ _
  obtain ⟨j,cost,post,exec⟩:=WordRAM.FieldCPU.run sc C H weights front back z eq start cap
  let Y:=StencilCode.after (liftTape X σ) park
  let target:=slice B C b Y z
  have bound:∀i,Y.ix i≤n+8:=fun i=>Nat.le_trans (post.moves.2 i) (Nat.add_le_add_left cost _)
  have lift:∀i,Small b i→index target i=Y.ix i:=keyAt B C _ _ cap bound
  have k (i:Nat) (sm:Small b i) : (liftTape X σ).ix i=index σ i:=ite_eq_left sm
  have lo:∀i,i≤27→index target i=Y.ix i:=fun i e=>lift _ (cap.down (by omega))
  have highAt (i:Nat) (low:27≤i) (sm:Small b i) :index target i=index σ i:=
    (lift _ sm).trans ((kept (liftTape X σ) i low).1.trans (k _ sm))
  unfold WordRAM.FieldCPU.state at exec
  rw [same] at exec
  refine ⟨target,_,exec,by omega,idx_eq (show Small b z from cap.down (by omega)),⟨?_,rfl,rfl,?_,?_,?_⟩,
    (lo 15 (by decide)).trans ((k 27 (cap.down (by omega))).trans fst),lo 2 (by decide),
    (lo 8 (by decide)).trans (k 8 (cap.down (by omega))),highAt⟩
  · intro i sm ran pin
    have q:=state.keep _ sm pin
    have h:=StencilQuiet.low t
    have a:i=0 ∨ i=1 ∨ 27≤i:=by unfold Arena.pinned at pin;omega
    rcases a with rfl|rfl|g
    · exact (lo 0 (by decide)).trans ((k 0 sm).trans q)
    · exact (lo 1 (by decide)).trans ((k 1 sm).trans q)
    exact (highAt _ g sm).trans q
  · intro i sm _;rw [lift i sm];exact bound _
  · intro i l r
    have keep:=(k i (cap.down (by omega))).trans (state.keep i (cap.down (by omega))
      (by unfold Arena.pinned;omega))
    have:i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6:=by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> exact (lo _ (by decide)).trans keep
  exact (lo _ (by decide)).trans ((k 9 (cap.down (by omega))).trans
    (state.keep 9 (cap.down (by omega)) (by unfold Arena.pinned;omega)))

#print axioms parkedCode
end Reseat
end Repair
end WordRAM.FieldCPU

