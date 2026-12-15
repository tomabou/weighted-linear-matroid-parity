import WordClockHeapWalk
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



open FiveScanFast (series eventTree sameOrder)
open FiveScan (levels order_perm extent listed)
open FiveIndexCost (counter)
open WordAudit.Clock.Agenda (sortCharge)
open WordAudit.Clock.Cap (remainder)

def unresolved (x:Sheet F P) (r w:Nat) :=
  let t:=task x
  let d:=FiveScanFast.height t
  let n:=t.xs.length
  let s:=(FiveScan.run t).misses.length
  4*sortCharge r w d n +
  4*n*(5+d*(274+2427*r+209*w)) +
  (WordClockTrace.start (eventTree t)).length*(268+2427*r+209*w) +
  (164+31*(6*n+12)) +
  11*(2*n+s) +
  48*(4*10*n+8*(6*n+3)+4*3*n) +
  176*n + 128*s

def effort (x:Sheet F P) (r w:Nat) :=
  expense r w x ((task x).xs.length*(task x).xs.length) (eventTree (task x))

theorem cash (v:Ready sc u x) (legal:u.Legal) (r w:Nat) :
    effort x r w+unresolved x r w ≤ remainder x r w := by
  have sz:=RoundState.countAxes v.state.mounted.st v.state.even
  change (task x).xs.length=2*(grand u+x.book.cs.length) at sz
  have pos:=(WordAudit.sizes legal).1
  have large:2≤(task x).xs.length:=by omega
  have bill:= (FiveScanFast.agree (task x)).1
  unfold effort expense unresolved remainder
  dsimp only
  unfold WordClockTrace.contests FiveIndexCost.counter
  rw [List.length_append,Nat.add_mul (WordClockTrace.start _).length]
  unfold FiveScanFast.run at *
  rw [bill]
  omega

theorem launch (L:WordAudit.Clock.Heap.Route b start pc q stop prog)
    (serve:Service a C u weights prog S sc x dec N R w K V M base start stop inv out)
    (regs:σ.pc.val=stop ∧ index σ 8=0 ∧ index σ 2=0)
    (engine:Engine sc u H dec K N R w V M)
    (live:Sound sc u x dec N V M (pair sc x) σ (eventTree (task x)) base 0)
    (state:inv (eventTree (task x)) ⟨σ,H⟩) :
    Part a C u weights prog S ⟨σ,H⟩ (out (FiveScan.run (task x)).winner)
      (FiveScan.reads (task x)) (effort x R w) := by
  have len:(model (earlier (task x)) (series (task x)) (eventTree (task x))).length ≤
      (task x).xs.length * (task x).xs.length:=by
    rw [sameOrder,(order_perm _).length_eq,←extent (task x).xs (task x).xs]
    exact List.length_filter_le _ _
  have g:=FiveScanTree.built (earlier (task x)) (FiveScanFast.step (task x)) (series (task x))
    (levels (task x)) (FiveScanFast.starts (task x))
  have depth:FiveScanTree.depth (eventTree (task x))=levels (task x):=g.2
  have on:Live sc u x dec N R w K V M base stop inv (eventTree (task x)) σ H:=by
    refine ⟨g.1,?_,?_,regs,engine,live,state⟩
    · rw [sameOrder];exact fun e h=>(listed _).mp h
    rw [depth];exact Nat.zero_lt_succ _
  rw [FiveScan.reads,←(FiveScanFast.agree (task x)).1]
  exact walkAll L serve on len

#print axioms launch
#print axioms cash
end Repair
end WordRAM.FieldCPU


