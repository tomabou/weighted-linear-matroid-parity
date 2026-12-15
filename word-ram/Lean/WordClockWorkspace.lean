import WordClockHeapFresh
import WordFieldArena
import WordThreadRoute

namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Out b f}
open StencilRelink (Buffer Frame)
open FiveStore (Store Op)
open FiveStoreBudget (tick credit adds forced)
open FiveBill (cells touches)
open RollKernel (Recipe)
open PortBill (physical)
open FiveBound (width)
variable {X Y : Tape F} {N w m D ret : Nat} {S T : FiveStore.Store F} {op : Op F}
  {front back : List Code} {a : Recipe .rect (2*k) (4*k+1)}


namespace Repair
open Native.Consult (Saved)
open Native.Probe (index)
open StencilPort (header)
open WordAudit.Clock.Heap (Touched)

variable {σ τ:State b f} {base len:Nat} {t:TensorBlocks.Table}

structure Parked (C:Codec F f) (x:Ctrl F P) (X:Tape F) (t:TensorBlocks.Table)
    (N D n:Nat) (σ:State b f) : Prop where
  fixed:∀i,Small b i→(i<2 ∨ 9<i)→Arena.pinned t N D X i→index σ i=X.ix i
  data:σ.data=fun a=>C.enc (X.mem a.val)
  out:σ.out=x.result.map (row b)
  low:∀ i,Small b i→(i<2 ∨ 9<i)→index σ i≤n
  saved:∀ i,2≤i→i<7→index σ (i+8)=X.ix i
  count:index σ 16=X.ix 9

theorem Parked.touched (p:Parked C x X t N D n σ) (small:Small b 26)
    (frame:Touched σ τ base len) (lo:D+N*9≤base) (hi:base+len≤X.ix (header t+1))
    (buf:Buffer t S N w D X) (endAt:X.ix (header t+1)≤n) :
    Parked C x X t N D n τ := by
  have f:=buf.ptr
  have l:=buf.live.rptr
  have z:=StencilQuiet.low t
  have main:∀i,Small b i→(i<2 ∨ 9<i)→Arena.pinned t N D X i→index τ i=X.ix i:=by
    intro i h range pin
    apply Eq.trans _ (p.fixed i h range pin)
    rcases range with a|a
    · exact frame.dims _ h a
    exact frame.keep _ h a (by unfold Arena.pinned at pin;omega)
  refine ⟨main,frame.data.trans p.data,frame.out.trans p.out,?_,?_,?_⟩
  · intro i h range
    have old:=p.low i h range
    rcases range with a|a
    · rw [frame.dims _ h a];exact old
    have:=frame.limit i h a
    omega
  · intro i a d
    rw [frame.keep _ (small.down (by omega)) (by omega) (by omega),p.saved i a d]
  rw [frame.keep _ (small.down (by omega)) (by omega) (by omega),p.count]

def visible (X:Tape F) (σ:State b f) := {X with ix:=fun i=> if 27≤i ∧ i<2^b then (Native.Probe.index σ i) else X.ix i}

theorem Parked.register (p:Parked C x X t N D n σ)
    (start:Start q u (pack x X pc) n)
    (buf:Buffer t S N w D X) :
    Start q u (pack x (visible X σ) pc) n ∧
    Buffer t S N w D (visible X σ) := by
  refine ⟨⟨⟨start.moves.1,?_⟩,start.prog,start.rows,start.pairs,start.columns⟩,
    Arena.preserve buf ?_ rfl⟩
  · intro i
    change (visible X σ).ix i≤n
    simp only [visible]
    split
    next eq=>exact p.low _ eq.2 (.inr (by omega))
    exact start.moves.2 _
  intro i pin
  simp only [visible]
  split
  next eq=>exact p.fixed _ eq.2 (.inr (by omega)) pin
  rfl

theorem Parked.restore (p:Parked C x X t N D n σ)
    (seven:index σ 7≤n) (eight:index σ 8≤n)
    (cap:Small b 26) :
    let τ:=Native.Probe.set σ 9 (index σ 16)
    Saved C x (visible X σ) τ n 2 := by
  intro τ
  have same (i:Nat) (h:Small b i) (ne:i≠9) : index τ i=index σ i:=
    Native.Probe.set_index h (cap.down (by omega)) ne
  have nine:index τ 9=index σ 16:=Native.Probe.set_ok (WordAudit.Clock.Merge.inside σ _)
  refine ⟨?_,p.data,p.out,?_,?_⟩
  · intro i hi fixed cond
    unfold StencilQuiet.Fixed at fixed
    simp only [visible]
    by_cases hh:27≤i
    · rw [ite_eq_left ⟨hh,hi⟩,same _ hi (by omega)]
    rw [ite_eq_right (by omega)]
    by_cases eq:i=9
    · subst i;exact nine.trans p.count
    rw [same _ hi eq]
    exact p.fixed _ hi (by omega) (by unfold Arena.pinned;omega)
  · intro i hi cond
    by_cases ie:i=9
    · subst i;rw [nine]
      exact p.low _ (cap.down (by omega)) (by omega)
    rw [same i (cap.down (by omega)) ie]
    by_cases low:i<2∨9<i
    · exact p.low _ (cap.down (by omega)) low
    have:i=7∨i=8:=by omega
    rcases this with rfl|rfl
    · exact seven
    exact eight
  intro i a d
  simp only [visible]
  rw [ite_eq_right (by omega),same _ (cap.down (by omega)) (by omega),p.saved i a d]

#print axioms Parked.touched
#print axioms Parked.register
#print axioms Parked.restore
end Repair
end WordRAM.FieldCPU


