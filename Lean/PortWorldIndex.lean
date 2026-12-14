import PortLaneColdLaunch
import PortWorldInit
import PortWorldRow

/-! Index-only instructions in the reserved low guard interval.
After the sentinel argument gives the provenance of all reads, the
guard registers can be reused even while some banks are untouched. -/
/-! A full literal row-initialization episode: strict price cut followed by the first ordered extraction and update. -/
namespace PortWorld
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRecordBank (Trees)

open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2500000

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}

open PortRecordBank (chosen labels ofLabels)
open PortLaunch.Records (ptr)
open PortRecordRoute (ord)
open FiveScanIndex (Tree items)
open FiveScanFast (axis)
set_option linter.unusedSectionVars false
open PortDeadlineHeap (spine head)
open PortLaneDirectory (Directory)
open PortLaneHeaders (Headers)
open PortLaneLayout (Geometry)
open FiveScanIndex (Good depth)
open PortLaneDirectory (replaceAt)
open PortLaneLayout (record)
open PortSeedThreshold (Edited source root clipped)
open PortIndexPacket (price deadline)
open ParityPrice (Lex)
open FiveScanIndex (extract)
open PortLaneAdvance (Done)
open PortChart.Replay (many manyRun)

structure Registers (y z : Ctrl F P) : Prop where
  keep : ∀ i,i<101 ∨ 128≤i → z.index i=y.index i
  val : z.value=y.value
  field : z.field=y.field
  res : z.result=y.result

def launchIndices : List Atom := [.mov 101 80,.mov 102 97,.mov 105 82]

theorem launchRegister (sc : Scalars P) (y : Ctrl F P) :
    Registers y (after sc y launchIndices) := by
  refine ⟨?_,rfl,rfl,rfl⟩
  intro i hi
  simp [launchIndices,after,act,setI,put,show i≠101 by omega,
    show i≠102 by omega,show i≠105 by omega]

theorem bumpRegister (y : Ctrl F P) :
    Registers y (setI y 101 (y.index 101+6)) :=
  ⟨fun i h => set_ne _ _ (by omega),rfl,rfl,rfl⟩

variable {m a : Nat} {r : Way prior} {bank : Way prior → Tree Nat Nat}
    {old : Way prior → Option Nat}

theorem Dock.register (h : Dock prior m bank old y) (w : Registers y z) :
    Dock prior m bank old z ∧ (zone prior).heap.state z=(zone prior).heap.state y := by
  let r : Way prior := PortRecordRoute.traceAt _ 0
  have e : PortSeedThreshold.Change y z m (record (zone prior).Q r) :=
    ⟨fun i hi _ _ => w.keep i (.inr hi),fun i _ => congrFun w.val i⟩
  have low := h.left
  have g := e.headers (Nat.le_refl m) (by omega) h.headers
  have o := e.layout (fun i q => Nat.le_trans low.1 (h.coldCells i q).1) h.dir h.layout
  refine ⟨⟨g,?_,o.1,h.progress,(w.keep _ (by decide)).trans h.allocation⟩,o.2⟩
  refine ⟨h.dir.start,h.dir.heapBefore,h.dir.recordBefore,?_,h.dir.clean⟩
  intro q
  have bound := (PortLaneLayout.interval (zone prior).Q q).1
  rw [w.keep _ (by omega)]
  exact (h.dir.cursor q).transport (Nat.le_refl m)
    (fun i _ _ ok=>w.keep _ (.inr ok.1)) (fun _=>id)

structure Outer (prior : Request t price D x) (y z : Ctrl F P) : Prop where
  keep : ∀ i,i<50 ∨ 128≤i ∧ i<(zone prior).R ∨ PortScanArena.limit D.u.n (x.index 2)≤i →
    z.index i=y.index i
  val : ∀ i,16≤i → i<(zone prior).R → z.value i=y.value i
  field : z.field=y.field
  res : z.result=y.result
  stack : z.index 87=y.index 87

theorem Outer.start (prior : Request t price D x) (y : Ctrl F P) :
    Outer prior y y := ⟨fun _ _=>rfl,fun _ _ _=>rfl,rfl,rfl,rfl⟩

theorem Outer.register {u : Ctrl F P} (h : Outer prior y z) (k : Registers z u) :
    Outer prior y u := by
  have a := PortScanArena.band D.u.n (x.index 2)
  have low := headerLow prior
  have lr : PortRefresh.cold D.u.n (x.index 2)=(zone prior).R := (PortRefresh.reserved (queueBase t D.u) (x.index 2) D.positive).1
  rw [←lr] at low
  unfold PortRefresh.cold at low
  exact ⟨fun i hi=>(k.keep i (by omega)).trans (h.keep i hi),
    fun i l r=>(congrFun k.val i).trans (h.val i l r),k.field.trans h.field,
    k.res.trans h.res,(k.keep _ (by decide)).trans h.stack⟩

theorem Outer.hold {u : Ctrl F P} (h : Outer prior y z)
    (hi : y.index 87+2*PortScanSort.levels D.N≤PortScanArena.limit D.u.n (x.index 2))
    (k : Hold (zone prior).R (PortScanSort.levels D.N) z u) :
    Outer prior y u :=
  ⟨fun i l=>(k.keep i (by rw [h.stack];omega)).trans (h.keep i l),
    fun i l r=>(k.val i l r).trans (h.val i l r),k.field.trans h.field,
    k.res.trans h.res,k.stack.trans h.stack⟩

#print axioms launchRegister
#print axioms bumpRegister
#print axioms Dock.register
#print axioms Outer.start
#print axioms Outer.register
#print axioms Outer.hold

end PortWorld


