import WordClockHeapLaunch
import WordClockHeapBuild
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


open WordAudit.Clock.Heap.Seed (Wired firstNode jobs)
open WordAudit.Clock.Heap (words)

def outstanding (x:Sheet F P) (r w:Nat) :=
  let t:=task x
  let d:=FiveScanFast.height t
  let n:=t.xs.length
  let s:=(FiveScan.run t).misses.length
  4*sortCharge r w d n +
  4*n*(5+d*(274+2427*r+209*w)) +
  (164+31*(6*n+12)) +
  11*(2*n+s) +
  48*(4*10*n+8*(6*n+3)+4*3*n) +
  96*n + 128*s

def seedCost (x:Sheet F P) (r w:Nat) :=
  let t:=task x
  20*jobs (eventTree t)+(WordClockTrace.start (eventTree t)).length*(268+2427*r+209*w)

theorem bytes (large:0<(task x).xs.length) :
    words (eventTree (task x)) + 4 ≤ 36*(task x).xs.length ∧
    jobs (eventTree (task x))+1 ≤ 4*(task x).xs.length := by
  have depth:FiveScanTree.depth (eventTree (task x))=levels (task x):=
    (FiveScanTree.built (earlier (task x)) (FiveScanFast.step (task x)) (series (task x))
      (levels (task x)) (FiveScanFast.starts (task x))).2
  have num:=WordAudit.Clock.Heap.Seed.jobs_le (eventTree (task x))
  have cells:=WordAudit.Clock.Heap.memory (eventTree (task x))
  rw [depth,levels,Nat.pow_succ] at num cells
  have:=Nat.log2_self_le (show 2*(task x).xs.length≠0 by omega)
  omega

theorem funds (v:Ready sc u x) (legal:u.Legal) (r w:Nat) :
    seedCost x r w + effort x r w+outstanding x r w ≤ remainder x r w := by
  have sz:=RoundState.countAxes v.state.mounted.st v.state.even
  change (task x).xs.length=2*(grand u+x.book.cs.length) at sz
  have pos:=(WordAudit.sizes legal).1
  have :=(bytes (x:=x) (by omega)).2
  have prior:=cash v legal r w
  unfold outstanding seedCost
  unfold unresolved at prior
  dsimp only at prior ⊢
  omega

variable {enter run back:Nat}

theorem seeded (first:WordAudit.Clock.Heap.Seed.Route b enter run back stop prog)
    (L:WordAudit.Clock.Heap.Route b start pc q stop prog)
    (serve:Service a C u weights prog S sc x dec N R w K V M base start stop inv out)
    (regs:σ.pc.val=enter ∧ index σ 8=firstNode (eventTree (task x)) base 0 ∧ index σ 2=0)
    (engine:Engine sc u H dec K N R w V M)
    (wired:Wired sc u x dec N V M (pair sc x) σ (eventTree (task x)) base 0 0)
    (control:∀τ Y, Touched σ τ base (words (eventTree (task x)))→τ.pc.val=stop→index τ 8=0→
      Engine sc u Y dec K N R w V M → Scratch.Clean H Y →
      WordAudit.Clock.Heap.Pins σ τ (eventTree (task x)) base → inv (eventTree (task x)) ⟨τ,Y⟩) :
    Part a C u weights prog S ⟨σ,H⟩ (out (FiveScan.run (task x)).winner)
      (FiveScan.reads (task x)) (seedCost x R w+effort x R w) := by
  have atStart:σ.pc.val=WordAudit.Clock.Heap.Seed.launchPc enter stop (firstNode (eventTree (task x)) base 0):=by
    have live:0<firstNode (eventTree (task x)) base 0:=by
      unfold eventTree levels at wired ⊢
      rw [FiveScanTree.build,FiveScanTree.join] at wired ⊢
      have big:=wired.1.big
      rw [firstNode]
      exact WordAudit.Clock.Heap.Seed.nonzero _ (by omega)
        (WordAudit.Clock.Heap.Seed.nonzero _ (by omega) (by omega))
    rw [WordAudit.Clock.Heap.Seed.launchPc,ite_eq_right (by omega)];exact regs.1
  obtain ⟨τ,Y,cost,run,clean,atT,zero,sound,touch,pin,eng,fee⟩:=WordAudit.Clock.Heap.Seed.buildClean
    (C:=C) (I:=env C u weights) first atStart engine regs.2.2 wired regs.2.1
  have fin:τ.pc.val=stop:=atT
  have after:=Repair.launch L serve ⟨fin,zero,touch.key.trans regs.2.2⟩ eng sound (control τ Y touch fin zero eng clean pin)
  rcases run with ⟨eq,_⟩|run
  · rw [eq]
    exact Part.pad (Nat.le_refl _) (Nat.le_add_left _ _) after
  exact Part.pad (Nat.le_refl _) (Nat.add_le_add_right fee _) (Part.host run after)

#print axioms seeded
#print axioms funds
end Repair
end WordRAM.FieldCPU


