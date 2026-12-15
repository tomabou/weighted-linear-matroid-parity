import WordAuditCampPop
import WordAuditLogger
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Weave
open WordAudit.Foreign.Select
open WordAudit.Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open WordOrbit.Address (axes)

open WordAudit.Anchor (Pinned matrix bid)
open WordOrbit.Raw (LowBank)
open PortChart.Exit.Doorway (Sites)
open FiveIndexCost (depth)
variable {buf:Nat→Nat→Int} {Y:File b} {cursor p miss front:Nat}


open WordRAM.FieldCPU (Driver Start env)
open WordRAM.FieldCPU.Arena (Shown)
open WordRAM.FieldCPU.Portal (Holes dest)
open WordRAM.FieldCPU.Portal.Loop (Armed enter complete Doors)
open WordRAM.FieldCPU.Joined (Exits)
open StencilRelink (Buffer)
open RollCode (Tape pack)
variable {X:Tape F} {ctrl:Ctrl F P} {seed:Nat} {out:Exits}
   {recipe:RollKernel.Recipe .rect (2*seed) (4*seed+1)} {S:FiveStore.Store F}
   {N W ptr:Nat} {weights : Ix b→Word b}
   {es : List (FiveStore.Op F)} {bills reads host : Nat} {post : Machine b f→Prop}


open WordRAM.Native.Pane (Directory address order)
open RollCode (Tape)
open WordRAM.FieldCPU.Gauss (arena high)
open StencilPort (header)
open PortChart (Job)
variable {R B A resume:Nat} {job:Job F P} {tab:TensorBlocks.Table}




open PortEpoch.Physical.Sparse (bitReal)

open WordAudit.Sensor (Control Progress)
variable {h:Mem b} {t:WordAudit.Tick F P} {bill:Bill}

open WordRAM.Native.Low32
open WordRAM.Native.Low32.Flat hiding axes
open WordRAM.Native.Low32.Flat.Freeze (passage)






variable {popAt:Nat}

/-- Invariant wiring. The only child ID and answer words in this code come from
the actual pop and the two return ports of the existing field driver. -/
structure Wiring (recipe:RollKernel.Recipe .rect (2*seed) (4*seed+1)) (b:Nat)
    (prog:List Code) (out:Exits) (pc start pos popAt done:Nat) : Prop where
  side:Lines b popAt (Nest.pop popAt done) prog
  pass:Lines b out.found (Nest.commit true popAt) prog
  fail:Lines b out.absent (Nest.commit false popAt) prog
  doors:Doors b pc out prog
  location:Lines b start (driveAt recipe.tab start pc) prog
  first:Lines b pos (announce pos start) prog
  base:Lines b (popAt+10) (emit (WidthScan.stash (header recipe.tab)) (popAt+10)) prog
  close:pos=popAt+10+width (WidthScan.stash (header recipe.tab))
  space:Small b 66
  doneAt:Small b done

structure Setup (tab:TensorBlocks.Table) (job:Job F P) (b:Nat) (X:Tape F)
    (S:FiveStore.Store F) (B W:Nat) (sc:Scalars P) (z x:Sheet F P) (buf:Nat→Nat→Int)
    (name:Nat→Nat) (D:Record) (top:Nat):Prop where
  metaEq:job.header=header tab
  placed:high job≤X.ix (header tab+1)
  buffer:Buffer tab S job.N W (arena tab job) X
  bank:LowBank sc (grand job.u) z.book buf
  pin:Pinned z x name top
  orig:Ready sc job.u z
  topOK:WordOrbit.Address.Room job.u D top
  dir:Pane.Directory b B (arena tab job) job.N X x.line name
  labels:Small b (axes z).length
  lim:∀i∈axes x,i<job.N
  ids:∀i∈x.book.cs,i<job.N

theorem Setup.space (w:Setup recipe.tab job b X S B W sc z x buf name D top)
    (pre:Start prog job.u (pack ctrl X (pc+2)) n) (sm:Small b n):
    Small b (arena recipe.tab job+64*job.N) ∧ job.N≤n:=by
  have lo:=gap job w.metaEq
  have hi:=w.placed
  have endAt:X.ix (header recipe.tab+1)≤n:=pre.moves.2 _
  exact ⟨sm.down (by omega),by omega⟩

theorem Wiring.lines (w:Wiring recipe b prog out pc start pos popAt done)
    (r:Option Nat) : Lines b (dest out r) (Nest.commit r.isSome popAt) prog:= by
  cases r
  · exact w.fail
  · exact w.pass

def gained (job:Job F P) := WidthScan.rate job.N+perCost job.u
def tariff (job:Job F P) := 564+13*job.N+stockedCost job.u job.N

structure Reply (h a:Mem b) (u:Input F P) (x:Sheet F P) (k:Nat) (t:WordAudit.Tick F P)
    (name:Nat→Nat) (xs:List Nat) : Prop extends Nest.Kept h a where
  now:∀i∈xs,WordRAM.get a .gram 8 22 i=Nest.encode (response u x i k t name)
  prior:∀i,Small b i→i∉xs→WordRAM.get a .gram 8 22 i=WordRAM.get h .gram 8 22 i

theorem Reply.nil:Reply h h u x k t name []:=⟨Nest.Kept.id,by simp,fun _ _ _=>rfl⟩
theorem Reply.cons (step:Reply h mem u x k t name [j])
    (rest:Reply mem Y.main u x k t name xs) (small:Small b j):
    Reply h Y.main u x k t name (j::xs):=by
  refine ⟨step.toKept.trans rest.toKept,?_,?_⟩
  · intro i mi
    by_cases next:i∈xs
    · exact rest.now _ next
    have eq:i=j:=by simpa [next] using mi
    subst i
    exact (rest.prior _ small next).trans (step.now _ (by simp))
  intro i si ne
  simp only [List.mem_cons,_root_.not_or] at ne
  exact (rest.prior _ si ne.2).trans (step.prior _ si (by simp [ne.1]))

#print axioms Reply.cons
end Foreign.Weave
end WordAudit
