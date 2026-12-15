import WordAuditLive
import WordFieldSealLight

/-! Recover the tape seen by a native call without assuming that the
low scratch registers still equal the previous abstract tape. The live
field directory and the two-word archive get separate, exact frames. -/
namespace WordContactView
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode ForestLine.Executable
open WordRAM.FieldCPU (Start)
open WordRAM.FieldCPU.Arena (Shown liftTape unpack)
open WordRAM.FieldCPU.Seal (kept slot)
open WordRAM.Native.Pane (Directory address)
open WordRAM.Native.Probe (index)
open WordAudit.Foreign.Weave (OnHeader)
open StencilRelink (Buffer)
open RollCode (Tape pack)
open TensorBlocks (Table)

set_option maxRecDepth 6200
set_option maxHeartbeats 800000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F]
  {b f n D N p w : Nat} {C : Codec F f} {u : Input F P}
  {X Y : Tape F} {T : Table} {x : Ctrl F P} {σ : State b f} {q : List Code}
  {s : Frontline F P} {name : Nat→Nat} {S : FiveStore.Store F}

omit [Lean.Grind.Field F] [DecidableEq F] in
theorem directory (old : Directory b n D N X s name)
    (names : ∀i∈s.desk.shelf.axes,name i<N) (axes : ∀i∈s.desk.shelf.axes,i<N)
    (len : s.desk.shelf.axes.length≤N)
    (h : ∀i,D+11*N≤i→i<D+16*N→Y.ix i=X.ix i) :
    Directory b n D N Y s name := by
  have a (i offset : Nat) (lt : i<N) (d : offset≤2) :
      Y.ix (address D N i+offset)=X.ix (address D N i+offset) := by
    apply h
    all_goals unfold address;omega
  refine ⟨old.lo,old.hi,old.cap,?_,?_,?_,?_⟩
  · intro i hi
    have p := old.hdr i hi
    have nt := names i hi
    exact ⟨p.base,p.endAt,p.cap,by rw [←Nat.add_zero (address D N (name i)),a _ 0 nt (by decide),Nat.add_zero];exact p.block,
      by rw [a _ 1 nt (by decide)];exact p.row,
      (a _ 2 nt (by decide)).trans p.label,p.limit⟩
  · intro j hj no
    exact (a _ 2 hj (by decide)).trans (old.absent j hj no)
  · intro i hi
    have lt := axes i hi
    have q : Y.ix (Pane.key D N i)=X.ix (Pane.key D N i) := by
      apply h
      all_goals unfold Pane.key;omega
    exact q.trans (old.ptr i hi)
  · intro j i hj
    have jlt : j<s.desk.shelf.axes.length := by
      by_contra! h
      rw [List.getElem?_eq_none (by omega)] at hj
      contradiction
    have q : Y.ix (Pane.order D N j)=X.ix (Pane.order D N j) := by
      apply h
      all_goals unfold Pane.order;omega
    exact q.trans (old.list j i hj)

theorem from_native [IntModule P] [LE P] [DecidableLE P] (state : Shown C x T N D X σ n) (pos : σ.pc.val=p)
    (start : Start q u (pack x X p) n) (buf : Buffer T S N w D X)
    (dir : Directory b n D N X s name) (names : ∀i∈s.desk.shelf.axes,name i<N)
    (axes : ∀i∈s.desk.shelf.axes,i<N) (len : s.desk.shelf.axes.length≤N)
    (headers : OnHeader σ X D N)
    (cap : Small b (slot D N+1)) (g : index σ (slot D N)=u.g)
    (tag : index σ (slot D N+1)=ParityPriceDigits.count u) :
    let Y := liftTape X σ
    lower b C (pack x Y p)=σ ∧ Start q u (pack x Y p) n ∧ Buffer T S N w D Y ∧
      Directory b n D N Y s name ∧ kept D N u Y := by
  obtain ⟨eq,limits,table⟩ := unpack state pos start buf
  have read (i : Nat) (h : Small b i) : (liftTape X σ).ix i=index σ i := by
    change (if i<2^b then index σ i else X.ix i)=_
    exact ite_eq_left h
  have d : Directory b n D N (liftTape X σ) s name := by
    apply directory dir names axes len
    intro i a z
    exact (read _ (dir.cap.down (Nat.le_trans (Nat.le_of_lt z) dir.hi))).trans (headers i a z)
  exact ⟨eq,limits,table,d,(read _ (cap.down (Nat.le_add_right _ _))).trans g,(read _ cap).trans tag⟩

#print axioms from_native
end WordContactView
