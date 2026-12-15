import PortChartGaugeWindow

/-! Search an ordered opposite-axis array. Each immutable four-word cell holds a raw coordinate, its mask address, and two addresses into the vector of depth-minus-price. The same array is reusable for every key on its side. -/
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
namespace Seek
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

structure Query (P : Type) where
  pivot : Nat
  rev : Bool
  mask : Nat→Bool
  target : ParityPrice.Lex P
  score : Nat→ParityPrice.Lex P

def Query.left (q : Query P) (i : Nat) := if q.rev then i else q.pivot
def Query.right (q : Query P) (i : Nat) := if q.rev then q.pivot else i
def Query.bit (q : Query P) (i : Nat) := (flags q.mask q.rev i).toNat
def Query.probe [Field F] (q : Query P) (s : Store F) (i : Nat) := eval s (q.left i) (q.right i)
def Query.hit [Field F] [DecidableEq F] [DecidableEq P] (q : Query P) (s : Store F) (i : Nat) :=
  q.mask i && decide (q.target=q.score i) && decide (q.probe s i≠0)

theorem Query.invert (q : Query P) (i : Nat) : q.bit i≠q.rev.toNat ↔ q.mask i=true := by
  unfold Query.bit StencilGaugeLane.flags
  cases q.rev <;> cases q.mask i <;> decide

def word (x : Ctrl F P) (p : Nat) : ParityPrice.Lex P :=
  ⟨x.value (x.index (p+2)),x.value (x.index (p+3))⟩

structure Cell (x : Ctrl F P) (f : Nat→ParityPrice.Lex P) (p i : Nat) : Prop where
  raw : x.index p=i
  gate : x.index (p+1)=x.index 27+i
  pair : word x p=f i

def Cells (x : Ctrl F P) (f : Nat→ParityPrice.Lex P) : Nat→List Nat→Prop
  | _,[] => True
  | p,i::ys => Cell x f p i ∧ Cells x f (p+4) ys

structure Bank (u : Input F P) (q : Query P) (x : Ctrl F P) : Prop where
  tip : x.index 24=q.pivot
  target : PriceBank.read x (ptrs 25 26)=q.target
  addr : 37≤x.index 27
  bits : Bits (tape x) (physical u.n) (flags q.mask q.rev)
  rev : x.index 28=q.rev.toNat
  zero : x.index 29=0

structure Ready (u : Input F P) (q : Query P) (x : Ctrl F P) (ys : List Nat) : Prop where
  bank : Bank u q x
  low : 37≤x.index 30
  stop : x.index 36=x.index 30+4*ys.length
  cells : Cells x q.score (x.index 30) ys

variable {q : Query P} {f : Nat→ParityPrice.Lex P}

theorem Window.cells (w : Window x y) (lo : 37≤p) (h : Cells x f p ys) : Cells y f p ys := by
  induction ys generalizing p with
  | nil => trivial
  | cons i ys ih =>
    obtain ⟨c,g⟩ := h
    refine ⟨⟨(w.keep _ (by unfold Fixed;omega)).trans c.raw,?_,?_⟩,ih (by omega) g⟩
    · rw [w.keep _ (by unfold Fixed;omega),w.keep 27 (by unfold Fixed;decide)];exact c.gate
    rw [←c.pair]
    exact w.read (by unfold Fixed;omega) (by unfold Fixed;omega)

theorem Window.bank (w : Window x y) (b : Bank u q x) : Bank u q y := by
  have start := b.addr
  have e := w.keep 27 (by unfold Fixed;decide)
  refine ⟨(w.keep _ (by unfold Fixed;decide)).trans b.tip,
    (w.read (by unfold Fixed;decide) (by unfold Fixed;decide)).trans b.target,
    by omega,⟨?_,?_⟩,(w.keep _ (by unfold Fixed;decide)).trans b.rev,
    (w.keep _ (by unfold Fixed;decide)).trans b.zero⟩
  · change 27≤y.index 27;omega
  intro i hi
  change y.index (y.index 27+i)=_
  rw [e,w.keep _ (by unfold Fixed;omega)]
  exact b.bits.data _ hi

theorem Window.next (w : Window x y) (h : Ready u q x (i::ys)) (c : y.index 30=x.index 30+4) :
    Ready u q y ys := by
  have lo := h.low
  refine ⟨w.bank h.bank,by omega,?_,?_⟩
  · rw [w.keep 36 (by unfold Fixed;decide),h.stop,List.length_cons,c];omega
  rw [c]
  exact w.cells (by omega) h.cells.2

#print axioms Window.next
end Seek
end PortGauge

