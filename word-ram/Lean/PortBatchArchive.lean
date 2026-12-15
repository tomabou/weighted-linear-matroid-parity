import PortBatchReplay
import PortPeelABI
import PortChartPositions

/-!
The compound operation keeps the metadata, flags, and logical locations
on either side of the mutable queue window. On return they still describe
the pre-transaction basis. The sentinel and surviving paired words locate
the exact changes for the subsequent physical relabeling.
-/
namespace PortBatchArchive
open Lean.Grind PortBill PortPrefix PortBatchReplay
open PortChart (Tracks Manifest Labels tape archive archiveDir flags queueBase positions extent)
open PortPivot (Bid)
open PortPeelABI (Guard)
open StencilPort (header)
open StencilPivotCursor (key)
open StencilPivotQueue (Pairs)
open StencilStartup (directory)
open RollCode (Tape pack)
open TensorBlocks (Table)
open FiveStore (Store)
open FiveBound (width)
open ParityCode

variable {F P : Type} {t : Table} {u : Input F P} {d : Bid} {L : Labels} {xs : Pairs}
  {x y z : Tape F} {ctrl : Ctrl F P} {pc save : Nat}

structure Banks (t : Table) (u : Input F P) (d : Bid) (L : Labels)
    (x : Ctrl F P) : Prop where
  tracked : Tracks t u L x
  manifest : Manifest t u d x
  room : extent t u≤x.index (header t+1)

structure Restored (t : Table) (u : Input F P) (d : Bid) (L : Labels)
    (xs : Pairs) (x : Ctrl F P) : Prop extends Banks t u d L x where
  ready : Replay t (physical u.n) (directory t u.n) (queueBase t u) xs.length xs (tape x)
  space : queueBase t u+5*xs.length<positions t u
  dim : x.index (header t)=physical u.n

theorem Banks.hold {x y : Ctrl F P} (b : Banks t u d L x)
    (g : Guard t (physical u.n) (directory t u.n) (queueBase t u) (tape x) (tape y)) :
    Banks t u d L y := by
  have low : key (directory t u.n) (physical u.n)+2 = archive t u.n := (archiveDir _ _).symm
  have mark : flags t u.n=archive t u.n+6 := rfl
  have base : queueBase t u=flags t u.n+ParityPriceDigits.count u := rfl
  have pos : positions t u=queueBase t u+2*physical u.n := rfl
  have limit : positions t u+ParityPriceDigits.count u≤(tape x).ix (header t+1) := b.room
  refine ⟨b.tracked.move ?_ ?_,b.manifest.move ?_,Nat.le_trans b.room g.base⟩
  · intro i hi
    exact g.fixed _ (by omega) (by omega) (.inl (by omega))
  · intro i hi
    exact g.fixed _ (by omega) (by omega) (.inr (by omega))
  intro i lo hi
  exact g.fixed _ (by omega) (by omega) (.inl (by omega))

theorem Banks.stable {x y : Ctrl F P} (b : Banks t u d L x)
    (g : StencilPivotCursor.Stable t (physical u.n) (directory t u.n) (tape x) (tape y)) :
    Banks t u d L y :=
  b.hold ⟨g.base,fun _ l h _ => g.free _ (by omega) h,g.field⟩

theorem Banks.frame {x y : Ctrl F P} (b : Banks t u d L x)
    (g : StencilRelink.Frame t (physical u.n) (directory t u.n) (tape x) (tape y)) :
    Banks t u d L y := b.stable (StencilPivotCursor.Stable.frame g)

theorem Banks.archive {x : Ctrl F P} {B : List Nat} (b : Banks t u d L x)
    (labels : PortChart.Identifies u L B) : PortRelease.Archive t u d B x := by
  have e := b.room
  unfold extent positions queueBase at e
  exact ⟨b.manifest,b.tracked.tags labels,by omega⟩

variable [Field F] [DecidableEq F] {s : Store F} {v : Book F P}

theorem restored (b : Banks t u d L (pack ctrl x save))
    (q : PortPeelABI.Output t s (physical u.n) (width u.n)
      (directory t u.n) (queueBase t u) xs x y)
    (result : PortPivotPaid.Output t u.n (directory t u.n) v s xs y z)
    (slots : 5*xs.length+1≤2*physical u.n) :
    Restored t u d L xs (pack ctrl z pc) := by
  have a := q.archive
  refine ⟨b.hold (q.guard.trans result.stable),?_,?_,result.buffer.live.dim⟩
  · exact recover q.queue result.stable result.empty rfl q.first a.sentinel a.space
  · change queueBase t u+5*xs.length<queueBase t u+2*physical u.n
    omega

#print axioms Banks.hold
#print axioms Banks.archive
#print axioms restored
end PortBatchArchive
