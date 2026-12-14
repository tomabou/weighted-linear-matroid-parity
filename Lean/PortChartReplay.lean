import PortChartCursor
import PortChartReplaySeek
import PortBatchArchive

/-! A closed, charged relabeling pass after a committed pivot stream. The raw witness words are recovered from the all-consumed queue by a verified end sentinel. Rejected probes must not invoke this pass. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open StencilPivotQueue (Pairs words)
variable {t : Table} {d : Bid} {L : Labels} {xs : Pairs}

namespace Replay

open PortBatchArchive (Restored Banks)

def launch (t : Table) := bases t ;;ₚ loads ;;ₚ hop 12 13 1 ;;ₚ block [.lit 11 0]
def cmd (t : Table) := launch t ;;ₚ rolls
def fee (u : Input F P) (xs : Pairs) := 32*(64*u.n)+4*count u+28+xs.length*(15*count u+11)

theorem launchRun (sc : Scalars P) (h : Restored t u d L xs x) :
    ∃ y, Runs sc u (launch t) x y (32*(64*u.n)+4*count u+27) ∧
      Untouched x y 10 23 ∧ Cursor t u L xs y := by
  have high := StencilPivotWindow.ceiling t
  have low := margin t u
  have label := flagHigh t u.n
  have metadata : 49<archive t u.n+1 := by unfold archive;omega
  have lead : 49<endAddr t u.n := by unfold endAddr StencilPivotCursor.key directory;omega
  obtain ⟨w,g,k,f,o⟩ := basesRun sc t u h.dim
  have sz : w.index (archive t u.n+1)=count u := (k.same _ (by omega)).trans h.manifest.pairs
  have atEnd : w.index (endAddr t u.n)=queueBase t u+5*xs.length := (k.same _ (by omega)).trans h.ready.stop
  have back : w.index (queueBase t u+5*xs.length)=queueBase t u+3*xs.length :=
    (k.same _ (by omega)).trans h.ready.start
  obtain ⟨z,q,m,c,a,b⟩ := reads sc f sz atEnd back (by omega)
  have p := hopRun sc u z 12 13 1 (by decide) (by decide) (by decide)
  rw [c] at p
  let v := jumped z 12 1 (count u)
  let y := after sc v [.lit 11 0]
  have same (i : Nat) (a : i≠11) (b : i≠12) : y.index i=z.index i := by
    simp only [y,v,after,act,key,jumped,ite_eq_right a,ite_eq_right b]
  have keep : Untouched x y 10 23 := by
    refine ⟨?_,m.field.trans k.field,m.val.trans k.val,m.res.trans k.res⟩
    intro i hi
    exact (same _ (by omega) (by omega)).trans
      ((m.same _ (by omega)).trans (k.same _ (by omega)))
  have ptr := (same 14 (by decide) (by decide)).trans a
  have stop := (same 15 (by decide) (by decide)).trans b
  have sp := h.space
  refine ⟨y,(g.seq (q.seq (p.seq (straight sc u v [.lit 11 0])))).mono ?_,keep,
    ⟨(same _ (by decide) (by decide)).trans ((m.same _ (by decide)).trans f),rfl,?_,
      (same _ (by decide) (by decide)).trans c,by omega,by omega,by omega,?_,
      h.tracked.move (fun _ _=>keep.same _ (by omega)) (fun _ _=>keep.same _ (by omega))⟩⟩
  · change 32*(64*u.n)+6+(17+(count u*4+2+1))≤_
    omega
  · change z.index 12+count u*1=positions t u
    rw [m.same _ (by decide),o,positions,queueBase];omega
  · rw [ptr]
    exact StencilPivotQueue.copy h.ready.data (fun _ _ _=>keep.same _ (by omega))

theorem run (sc : Scalars P) (h : Restored t u d L xs x) :
    ∃ y, Runs sc u (cmd t) x y (fee u xs) ∧ Changed t u x y 10 ∧ Banks t u d (travel L xs) y := by
  obtain ⟨z,p,f,k⟩ := launchRun sc h
  obtain ⟨y,q,c,v⟩ := rollsRun sc k
  have frame := (f.changed t u).trans (c.shrink (by decide))
  refine ⟨y,(p.seq q).mono (by unfold fee;omega),frame,v,frame.manifest h.manifest,?_⟩
  have high := StencilPivotWindow.ceiling t
  have l : header t+1<flags t u.n := by unfold flags archive;omega
  have r : header t+1<positions t u := by unfold positions queueBase;omega
  rw [frame.same _ (by omega) (.inl l) (.inl r)]
  exact h.room

#print axioms run
end Replay
end PortChart
