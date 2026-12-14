import PortAtlasCircuit
import PortAtlasShift
/-! The positive clock moves both Lex words of every physical label
according to the actual role buffer, not the initial basis sentinel.
Unused slots need not have a canonical code. -/
namespace PortAtlas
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
open PortLaunch.Records (base)
open ForestLine.Executable (Desk)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd}
open PortFreshBank (top)
open PortScanArena (mark)
open PortChart.Replay (Untouched hop jumped hopRun many manyRun)
variable {u : Input F P} {i j p q n m R : Nat}

open PortRole (Plan Rebuilt rebuild task)
open PortLaunch.Records (ptr Item)
open PortSeedPair (floor plant pad)
open PortScanTariff (packet)
open PortCold (Sealed)
variable {a : Desk F P} {prior : Request t price D x}
open PortLaneProofBill (orient)
open PortClockShift (snapshot snapshotRun pair)
variable {e : Nat×Nat} {v w : Ctrl F P}

open ParityPrice (Lex half)
open PortRole (bank bits armAt)
open PortClockShift (code shifted halve atHalf sweepRun delta cache)
open PortAtlasShift (role)
variable {δ : Lex P}


def turn (t : Table) := armAt t ;;ₚ block halve ;;ₚ PortClockShift.sweep

structure Turned (t : Table) (D : Job F P) (a : Desk F P)
    (δ : Lex P) (x y : Ctrl F P) : Prop where
  keep : ∀ i,i<10 ∨ (37<i ∧ i≠97) → y.index i=x.index i
  val : ∀ i,i≠12 → i≠13 → i<base t D ∨ base t D+2*(4*D.u.n)≤i → y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result
  pointer : y.index 23=base t D
  amount : PortIndexPacket.price y 12=δ
  changed : ∀ i,i∈(task D a).xs → PortIndexPacket.price y (ptr (base t D) i)=
    ParityGuard.move (a.s.g.role i) (PortIndexPacket.price x (ptr (base t D) i)) δ

theorem turnRun (h : Plan t D R a y) (wide : 128≤header t) (hi : 128≤y.index 101) :
    ∃ z,Runs D.sc D.u (turn t) y z (451*D.N+82) ∧ Turned t D a (delta D.sc y) y z := by
  obtain ⟨v,early,k⟩ := h.inputAt wide
  let w := after D.sc v halve
  have high : 16≤cache v := by unfold cache;rw [k.keep _ (by decide)];omega
  obtain ⟨amt,fix,vals,field,res⟩ := atHalf D.sc v high
  have side := h.span wide
  have size : 128≤bank D.u.n R := by unfold bank;omega
  let s := fun i=>role (bits D.u.n R y i)
  have labels (i) (l : i<4*D.u.n) : role (w.index (bank D.u.n R+i))=s i := by
    unfold w
    rw [fix _ (by omega),k.read.roles i l]
  have p : w.index 23=base t D := (fix _ (by decide)).trans k.addr
  obtain ⟨z,r,f⟩ := PortAtlasShift.run D.sc D.u s p
    ((fix _ (by decide)).trans k.read.rolePtr) ((fix _ (by decide)).trans k.read.width)
    (by omega) (by omega) labels
  have eq : PortIndexPacket.price w 12=delta D.sc y := by
    rw [show PortIndexPacket.price w 12=_ from amt]
    unfold delta cache PortDeadlineMerge.key
    rw [k.val,k.keep _ (by decide)]
  refine ⟨z,(early.seq ((straight D.sc D.u v halve).seq r)).mono ?_,
    fun i l=>(f.keep i (by omega)).trans ((fix i (by omega)).trans (k.keep i l)),
    fun i l a e=>(f.val i e).trans ((vals i l a).trans (congrFun k.val i)),
    f.field.trans (field.trans k.field),f.res.trans (res.trans k.res),
    (f.keep _ (by decide)).trans p,?_,?_⟩
  · change 450*D.N+72+(4+(15*(4*D.u.n)+6))≤_
    unfold Job.N;omega
  · rw [←eq,PortIndexPacket.price,PortIndexPacket.price,f.val _ (by omega),f.val _ (by omega)]
  intro i live
  have li := PortRole.labelBound D i live
  have ri : s i=a.s.g.role i := by
    unfold s bits
    rw [h.words i (h.layout.subset live),PortAtlasShift.inverse]
  have old : PortIndexPacket.price w (ptr (base t D) i)=PortIndexPacket.price y (ptr (base t D) i) := by
    unfold PortIndexPacket.price w
    rw [vals _ (by unfold ptr;omega) (by unfold ptr;omega),
      vals _ (by unfold ptr;omega) (by unfold ptr;omega),k.val]
  rw [f.changed i li,eq,old,ri]

#print axioms turnRun
end PortAtlas
