import PortChartGaugeStamp

/-! The immutable side arrays are global per chart, not copied per key. Only the current mask has a mutable aligned copy. Cards use seven index words each; no pivot or chosen field denominator is stored. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)

open StencilGaugeLane (flags)
open StencilClipLane (Bits)
open StencilPivotBuild (probe firstFee)
open PortChart.PriceBank (At ptrs read)
open StencilPivotWindow (ceiling bounds)
open StencilShearScalar (Preserve Saved)
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Deck
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

structure Still (L A : Nat) (x y : Ctrl F P) : Prop where
  ix : ∀i,L≤i → i<A → y.index i=x.index i
  value : y.value=x.value

theorem Still.refl (x : Ctrl F P) : Still M A x x := ⟨fun _ _ _=>rfl,rfl⟩
theorem Still.trans (a : Still M A x y) (b : Still M A y z) : Still M A x z :=
  ⟨fun _ l h=>(b.ix _ l h).trans (a.ix _ l h),b.value.trans a.value⟩

def Strip (M : Nat) (x : Ctrl F P) (f : Nat→ParityPrice.Lex P) : Nat→List Nat→Prop
  | _,[] => True
  | p,i::ys => x.index p=i ∧ x.index (p+1)=M+i ∧ Seek.word x p=f i ∧ Strip M x f (p+4) ys

def value (x : Ctrl F P) (p : Nat) : ParityPrice.Lex P := ⟨x.value p,x.value (p+1)⟩

structure Card (N M A : Nat) (x : Ctrl F P) (q : Query P) (ys : List Nat) (J : Nat) : Prop where
  low : M+N≤J
  high : J+7≤A
  pivot : x.index J=q.pivot
  target : value x (x.index (J+1))=q.target
  rev : x.index (J+2)=q.rev.toNat
  first : M+N≤x.index (J+3)
  last : x.index (J+3)+N≤A
  source : ∀i<N,x.index (x.index (J+3)+i)=(q.mask i).toNat
  start : M+N≤x.index (J+4)
  limit : x.index (J+5)≤A
  stop : x.index (J+5)=x.index (J+4)+4*ys.length
  cells : Strip M x q.score (x.index (J+4)) ys
  scratch : x.index (J+6)=M

variable {f : Nat→ParityPrice.Lex P}

theorem Strip.keep (h : Strip M x f p ys) (a : Still (M+N) A x y)
    (lo : M+N≤p) (hi : p+4*ys.length≤A) : Strip M y f p ys := by
  induction ys generalizing p with
  | nil => trivial
  | cons i ys ih =>
    obtain ⟨raw,addr,cost,rest⟩ := h
    rw [List.length_cons] at hi
    refine ⟨(a.ix _ lo (by omega)).trans raw,(a.ix _ (by omega) (by omega)).trans addr,
      ?_,ih rest (by omega) (by omega)⟩
    rw [←cost,Seek.word,Seek.word,a.value,a.ix (p+2) (by omega) (by omega),
      a.ix (p+3) (by omega) (by omega)]

theorem Strip.cells (h : Strip M x f p ys) (e : x.index 27=M) : Cells x f p ys := by
  induction ys generalizing p with
  | nil => trivial
  | cons i ys ih =>
    obtain ⟨raw,addr,cost,rest⟩ := h
    exact ⟨⟨raw,by rw [e];exact addr,cost⟩,ih rest⟩

theorem Card.keep (c : Card N M A x q ys J) (a : Still (M+N) A x y) :
    Card N M A y q ys J := by
  have lo := c.low
  have hi := c.high
  have e (n : Nat) (m : n<7) : y.index (J+n)=x.index (J+n) := a.ix _ (by omega) (by omega)
  have l := c.first
  have m := c.last
  refine ⟨lo,hi,(e 0 (by decide)).trans c.pivot,?_,(e 2 (by decide)).trans c.rev,
    ?_,?_,?_,?_,?_,?_,?_,(e 6 (by decide)).trans c.scratch⟩
  · rw [e 1 (by decide),←c.target,value,value,a.value]
  · rw [e 3 (by decide)];exact l
  · rw [e 3 (by decide)];exact m
  · intro i h
    rw [e 3 (by decide),a.ix _ (by omega) (by omega)]
    exact c.source _ h
  · rw [e 4 (by decide)];exact c.start
  · rw [e 5 (by decide)];exact c.limit
  · rw [e 5 (by decide),e 4 (by decide)];exact c.stop
  rw [e 4 (by decide)]
  exact c.cells.keep a c.start (c.stop ▸ c.limit)

#print axioms Card.keep
end Deck
end PortGauge

