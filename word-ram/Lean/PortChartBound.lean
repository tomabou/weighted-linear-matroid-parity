import PortChartLogicalPath
import PortTracked
import PortReplayRun

/-! The stored charged transcript determines the true labelled primal basis; no independently chosen status vector is required. The final dual (odd-cut) witness is still a separate substantive obligation. -/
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


open PortBill (physical)
open StencilPivotQueue (Pairs)
open StencilStartup (directory)
open StencilRelink (Buffer)
open PortBatchArchive (Banks)
open PortPivotSeries (Legal)
open FiveStore (eval Store)
open FiveBound (width)
open TensorBlocks (Table)

namespace Logical
variable {t : Table} {d : Bid} {D : Job F P} {s : Store F} {S : Labels}
    {Q : ParityInit.Table Nat F} {xs : Pairs} {price : Cmd}

structure Bound (t : Table) (u : Input F P) (d : Bid) (s : Store F)
    (S : Labels) (Q : ParityInit.Table Nat F) (x : Ctrl F P) : Prop where
  banks : Banks t u d (evenLabels S) x
  buffer : Buffer t s (PortBill.physical u.n) (width u.n) (directory t u.n) (tape x)
  image : Image (normalized u) u.rows (List.range (span u)) (PortBill.physical u.n) (eval s) S Q

omit [IntModule P] [LE P] [DecidableLE P] in
theorem Bound.archive (h : Bound t u d s S Q x) : PortRelease.Archive t u d Q.B x :=
  h.banks.archive h.image.current

omit [IntModule P] [LE P] [DecidableLE P] in
theorem Bound.basis (h : Bound t u d s S Q x) : Basis (normalized u) u.rows Q.B :=
  h.image.valid.basis

variable {v : PortPrefix.Book F P} {ctrl : Ctrl F P} {w : RollCode.Tape F}

omit [IntModule P] [LE P] [DecidableLE P] in
theorem Bound.exchange (h : Bound t u d s S Q x) (good : Legal (PortBill.physical u.n) (eval s) xs)
    (out : PortReplayRun.Result t u d (evenLabels S) v s xs ctrl i w y) :
    ∃ Q', Path S Q xs Q' ∧ Bound t u d (PortPivotSeries.store u.n s xs) (travel S xs) Q' y := by
  obtain ⟨Q',path,m⟩ := h.image.stored u.n good
  have b := out.banks
  rw [evenTravel] at b
  exact ⟨Q',path,b,out.buffer,m⟩

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem fromStart [DecidableEq P] (h : PortTracked.Start t price D x) :
    Bound t D.u D.d (FiveStore.initial (phase2 D.u D.d).M)
      (initial (phase2 D.u D.d).B) (phase2 D.u D.d) x := by
  refine ⟨⟨h.tracks,h.archive.metadata,h.space⟩,h.state.buffer,?_⟩
  rw [FiveStore.initial_exact]
  have v := phase2_valid D.win D.stamped D.even
  rw [fullLabels D.u D.even] at v
  exact Image.initialized v List.nodup_range
    (fun _ hi=>Nat.lt_of_lt_of_le (List.mem_range.mp hi) D.dim)

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Bound.ready {a : RollKernel.Recipe .rect (2*k) (4*k+1)} {J : Type}
    (h : Bound a.tab u d s S Q x) (ret : Nat) (front gap : Program) (sc : Scalars P)
    (pc : x.pc=addr (PortRelease.before a ret front gap)) (empty : x.result=[])
    (proof : PortTrueExit.Witness sc u Q.B J) : PortTrueExit.Ready a ret front gap sc u x :=
  ⟨pc,empty,h.buffer.live.dim,d,Q.B,J,h.archive,⟨proof⟩⟩

#print axioms fromStart
#print axioms Bound.exchange
#print axioms Bound.ready
end Logical
end PortChart
