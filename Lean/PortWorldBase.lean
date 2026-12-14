import PortRefreshSeedRun
import PortSeedSeal
import StencilClipSpec

/-! A forward strict scan on an arbitrary contracted chart.  Independent
height banks are padded to the full label universe; only the number
of actual senders is restricted.  No equality is required off support. -/
namespace PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortRecordStart (Banks output roles)
open PortFreshBank (Space)
open PortScanArena (Arena Protected)
open StencilRelink (Buffer)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd}


structure Request (t : Table) (_price : Cmd) (D : Job F P) (x : Ctrl F P) where
  desk : Desk F P
  s : FiveStore.Store F
  matrix : StencilClipSpec.agrees desk.shelf.M (FiveStore.eval s) desk.shelf.rows desk.shelf.cols
  perm : (PortRefresh.rows D.u.n desk).Perm desk.shelf.rows ∧
    (PortRefresh.cols D.u.n desk).Perm desk.shelf.cols
  clear : desk.shelf.axes.Nodup
  bound : ∀ i∈desk.shelf.axes,i<D.N
  few : desk.shelf.axes.length≤4*(8*D.u.n)
  mouths : PortRefresh.lanes D.u.n desk none≤desk.shelf.axes.length
  zero : 0∈desk.shelf.axes
  geo : 128≤queueBase t D.u ∧ queueBase t D.u+2*D.N≤extent t D.u ∧
    extent t D.u+D.N≤x.index 2 ∧ 128≤x.index 2

abbrev Request.task (p : Request t price D x) := PortRefresh.task D.u.n p.desk none

def labelsOf (prior : Request t price D x) (row : Bool) :=
  PortRefresh.mouths D.u.n prior.desk none row

def count (prior : Request t price D x) :=
  PortRefresh.lanes D.u.n prior.desk none

def zone (_prior : Request t price D x) := PortRefresh.zone t D.u (x.index 2)

theorem Request.same (prior : Request t price D x) :
    prior.task.xs.Perm prior.desk.shelf.axes := prior.perm.1.append prior.perm.2

theorem span (prior : Request t price D x) :
    prior.task.xs.length≤4*(8*D.u.n) :=
  Nat.le_trans (Nat.le_of_eq prior.same.length_eq) prior.few

structure Memory (t : Table) (D : Job F P) (s : FiveStore.Store F) (y : Ctrl F P) : Prop where
  space : Space t D.u y
  buffer : Buffer t s D.N (width D.u.n) (directory t D.u.n) (tape y)

theorem Memory.protect {s : FiveStore.Store F} (m : Memory t D s x) {R : Nat}
    (ar : Arena t D.u R x) (g : Protected t D.u R x y) : Memory t D s y :=
  ⟨(g.mask ar).space m.space ((g.strong ar.above).2.1.trans m.space.dim),
    g.buffer ar m.buffer⟩

structure Padded (prior : Request t price D x) (y : Ctrl F P) (trees : Trees) : Prop where
  arena : Arena t D.u (x.index 2) y
  chart : Memory t D prior.s y
  heap : PortRefresh.Filled t D.u (x.index 2) y prior.desk none trees
  board : PortRefresh.RawBoard t D.u (x.index 2) y prior.desk none
  base : y.index 80=(zone prior).Q
  stop : y.index 82=(zone prior).Q+12*count prior
  total : y.index 70=(zone prior).Q+12*2^(zone prior).d
  padding : PortSeedPair.pads y (zone prior) (count prior) (2^(zone prior).d)

variable {prior : Request t price D x}

theorem Padded.ofRaw (ar : Arena t D.u (x.index 2) y)
    (m : Memory t D prior.s y)
    (h : PortRefresh.Padded t D.u (x.index 2) y prior.desk none trees) :
    Padded prior y trees :=
  ⟨ar,m,h.toFilled,h.board,h.base,h.stop,h.total,h.padding⟩

theorem Padded.raw (h : Padded prior y trees) :
    PortRefresh.Padded t D.u (x.index 2) y prior.desk none trees :=
  ⟨h.heap,h.board,h.base,h.stop,h.total,h.padding⟩

theorem Padded.paddedNext (h : Padded prior y trees) (wide : 128≤header t)
    (keep : ∀ i,i<58 ∨ 97≤i → z.index i=y.index i)
    (end70 : z.index 70=y.index 70) (base80 : z.index 80=y.index 80)
    (stop82 : z.index 82=y.index 82)
    (val : z.value=y.value) (field : z.field=y.field) (res : z.result=y.result) :
    Padded prior z trees := by
  have g : Protected t D.u (x.index 2) y z :=
    ⟨fun i p _ _=>keep i (by omega),fun _ _=>congrFun field _,fun _ _ _=>congrFun val _,res⟩
  exact ofRaw (g.arena h.arena) (h.chart.protect h.arena g)
    (h.raw.next wide keep end70 base80 stop82 val field res)

#print axioms Memory.protect
#print axioms Padded.paddedNext
end PortWorld

