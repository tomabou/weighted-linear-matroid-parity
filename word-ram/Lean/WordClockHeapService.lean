import WordClockHeapFrame
import WordClockCapFund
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

/-- Actual native segment. The read budget pays the exact Stencil toll
once; host counts through the ordinary wrapper code only. The output is
the actual machine, not an arbitrary unbounded witness to Buffer. -/
def Part (a:Recipe .rect (2*k) (4*k+1)) (C:Codec F f) (u:Input F P)
    (weights:Ix b→Word b) (prog:List Code) (_S:FiveStore.Store F)
    (s:Machine b f) (post:Machine b f→Prop) (r h:Nat) :=
  ∃ t p, Run C (env C u weights) prog s (.step t) p ∧ post t ∧ p≤h+r*inspect a u.n

theorem Part.more (run:Part a C u weights prog S s post n h)
    (next:∀t,post t→Part a C u weights prog S t ret d len) :
    Part a C u weights prog S s ret (n+d) (h+len) := by
  obtain ⟨t,p,exec,ok,fee⟩:=run
  obtain ⟨z,q,rest,done,price⟩:=next t ok
  refine ⟨z,_,exec.append rest,done,?_⟩
  rw [Nat.add_mul];omega

theorem Part.host {t:Machine b f} (run:Run C (env C u weights) prog s (.step t) h)
    (next:Part a C u weights prog S t post n len) :
    Part a C u weights prog S s post n (h+len) := by
  obtain ⟨z,q,rest,done,price⟩:=next
  exact ⟨z,_,run.append rest,done,by omega⟩

theorem Part.pad (r:n≤d) (p:h≤len) (s₀:Part a C u weights prog S s post n h) :
    Part a C u weights prog S s post d len := by
  obtain ⟨z,q,run,done,cost⟩:=s₀
  exact ⟨z,q,run,done,Nat.le_trans cost (Nat.add_le_add p (Nat.mul_le_mul_right _ r))⟩

abbrev Bank (x:Sheet F P) := Tree Key (FiveScanFast.Lane (task x))

def Served (sc:Scalars P) (u:Input F P) (x:Sheet F P)
    (dec:Coord→Option Nat) (N R w K:Nat) (V:Store) (M:Nat→Int)
    (base start stop:Nat) (inv:Bank x→Machine b f→Prop)
    (t:Bank x) (σ:State b f) (m:Machine b f) :=
  m.cpu.pc.val=start ∧ Engine sc u m.file dec K N R w V M ∧
  Isolated σ m.cpu base (words t) (owner (pair sc x) t base) ∧
  Replaced sc u x dec N V M (pair sc x) (FiveScanFast.step (task x)) m.cpu t base 0 ∧
  index m.cpu 8=index σ (owner (pair sc x) t base+3) ∧
  ∀τ Y, Touched m.cpu τ base (words t)→τ.pc.val=stop→index τ 8=0→
    Engine sc u Y dec K N R w V M →
    Scratch.Clean m.file Y → WordAudit.Clock.Heap.Pins m.cpu τ t base →
    inv (pop (earlier (task x)) (FiveScanFast.step (task x)) t).1 ⟨τ,Y⟩

structure Live (sc:Scalars P) (u:Input F P) (x:Sheet F P)
    (dec:Coord→Option Nat) (N R w K:Nat) (V:Store) (M:Nat→Int)
    (base stop:Nat) (inv:Bank x→Machine b f→Prop)
    (t:Bank x) (σ:State b f) (H:File b) : Prop where
  good:Good (earlier (task x)) (FiveScanFast.series (task x)) t
  listed:∀ e∈model (earlier (task x)) (FiveScanFast.series (task x)) t,Listed (task x) e
  deep:0<FiveScanTree.depth t
  regs:σ.pc.val=stop ∧ index σ 8=0 ∧ index σ 2=0
  engine:Engine sc u H dec K N R w V M
  state:Sound sc u x dec N V M (pair sc x) σ t base 0
  control:inv t ⟨σ,H⟩

variable {t:Bank x} {inv:Bank x→Machine b f→Prop}
  {out:Option Key→Machine b f→Prop}

theorem senderOrder (sc:Scalars P) (x:Sheet F P) :
    WordAudit.Clock.Heap.le (pair sc x)=earlier (task x) := by
  funext i j;exact (WordClockMin.compare sc x i j).symm

theorem progress (L:WordAudit.Clock.Heap.Route b start pc q stop prog)
    (on:Live sc u x dec N R w K V M base stop inv t σ H)
    (input:Served sc u x dec N R w K V M base start stop inv t σ s) :
    ∃ τ Y cost, Run C (env C u weights) prog s (.step ⟨τ,Y⟩) cost ∧
      Live sc u x dec N R w K V M base stop inv
        (pop (earlier (task x)) (FiveScanFast.step (task x)) t).1 τ Y ∧
      cost+19 ≤ 19*(pop (earlier (task x)) (FiveScanFast.step (task x)) t).2 +
        (repair (earlier (task x)) (FiveScanFast.step (task x)) t).length*(268+2427*R+209*w) := by
  obtain ⟨a,e,f,g,p,h⟩:=input
  obtain ⟨τ,Y,cost,run,clean,atT,no,ok,fr,pin,eng,fee⟩:=WordAudit.Clock.Heap.amendClean
    (C:=C) (I:=env C u weights) L a e on.state on.deep f g p
  rw [senderOrder] at ok fee
  obtain ⟨valid,mo,depth,_⟩:=FiveScanTree.serving (earlier (task x)) _ _
    (FiveScanFast.cursor _) on.good
  refine ⟨τ,Y,cost,run,⟨valid,?_,?_,⟨atT,no,fr.key.trans f.zero⟩,eng,ok,h τ Y fr atT no eng clean pin⟩,fee⟩
  · rw [mo]
    exact fun e m=>on.listed e (List.mem_of_mem_tail m)
  rw [depth];exact on.deep

#print axioms progress
end Repair
end WordRAM.FieldCPU


