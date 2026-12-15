
import WordClockReseat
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

structure Linked (X:Tape F) (base p q:Nat) : Prop where
  root:X.ix 27=base
  hit:X.ix base=p+1
  leaf:X.ix (p+4)=q
  big:27≤base
  low:27≤p
  body:27≤q

def slice (K:Ctrl F P) (C:Codec F f) (b:Nat) (X:Tape F) (endPc:Nat) :=
  lower b C (pack K X endPc)

theorem keyAt (K:Ctrl F P) (C:Codec F f) (X:Tape F) (endPc:Nat)
    (room:Small b n) (bounded:∀i,X.ix i≤n) (i:Nat) (low:Small b i) :
    index (slice K C b X endPc) i=X.ix i:=by
  simp only [index,slice,lower,pack,idx_eq low,idx_eq (room.down (bounded i))]

structure Armed (C:Codec F f) (B:Ctrl F P) (X:Tape F) (t:TensorBlocks.Table)
    (N D₀ n base p q:Nat) (σ:State b f) : Prop where
  parked:Parked C B X t N D₀ n σ
  high:∀i,27≤i→Small b i→index σ i=X.ix i
  root:index σ 15=base
  ptr:index σ 3=p+1
  zero:index σ 2=0
  up:index σ 8=X.ix (p+3)
  right:index σ 17=q+1
  advance:index σ 18=q+2

theorem arm (sc:Scalars P) (C:Codec F f) (weights:Ix b→Word b) (H:File b)
    (L:Site prog code miss pc)
    (s:Start prog u (pack B X miss) n) (room:Small b (n+24))
    (free:27≤X.ix (StencilPort.header t+1)) (lit:Small b pc) (link:Linked X base p q) :
    ∃τ fee, Run C (env C u weights) prog (state C H (pack B X miss))
      (.step ⟨τ,H⟩) fee ∧ fee≤25 ∧ τ.pc.val=pc ∧
      Armed C B X t N D₀ (n+24) base p q τ ∧
      index τ 6=X.ix (q+2) ∧ index τ 4=X.ix (q+3) ∧ index τ 5=X.ix (q+4) := by
  obtain ⟨front,back,rfl,rfl⟩:=L
  obtain ⟨j,cost,post,exec⟩:=WordRAM.FieldCPU.run sc C H weights front back pc (runs X) s room
  let τ:=slice B C b (enter X) pc
  have bound:∀i,(enter X).ix i≤n+24:=fun i=>Nat.le_trans (post.moves.2 i) (Nat.add_le_add_left cost _)
  have lift:∀i,Small b i→index τ i=(enter X).ix i:=keyAt B C _ _ room bound
  have lit₀:Small b 27:=room.down (by
    have cap:base≤n:=link.root ▸ (show X.ix 27≤n from s.moves.2 27)
    have:=link.big;omega)
  have lo:∀i,i≤27→index τ i=(enter X).ix i:=fun i h=>lift _ (lit₀.down h)
  obtain ⟨hzero,saved,r15,count⟩:=stash X
  obtain ⟨a,d,r,e,u,v,w⟩:=entry X link.big link.root link.hit link.low link.leaf link.body
  refine ⟨τ,_,exec,by omega,idx_eq lit,⟨?_,?_,(lo _ (by decide)).trans (r15.trans link.root),
    (lo _ (by decide)).trans a,(lo _ (by decide)).trans hzero,(lo _ (by decide)).trans d,
    (lo _ (by decide)).trans r,(lo _ (by decide)).trans e⟩,(lo _ (by decide)).trans u,
    (lo _ (by decide)).trans v,(lo _ (by decide)).trans w⟩
  · refine ⟨?_,rfl,rfl,?_,?_,(lo _ (by decide)).trans count⟩
    · intro i sm far pin
      have := StencilQuiet.low t
      have ab:high i:=by unfold high;unfold Arena.pinned at pin;omega
      exact (lift i sm).trans (freeze X _ ab)
    · intro i sm _;rw [lift i sm];exact bound _
    exact fun i head end' =>(lo _ (by omega)).trans (saved _ head end')
  exact fun i hi sm=>(lift i sm).trans (freeze X _ (.inr hi))

#print axioms arm
end Reseat
end Repair
end WordRAM.FieldCPU
