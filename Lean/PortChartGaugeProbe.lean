import PortChartGaugeFetch

/-! An oriented raw Stencil lookup in the search loop. A probe costs one ordinary buffered read, not a rank append. -/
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
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {q : Query P} {f : Nat→ParityPrice.Lex P}

def leftward := block [.mov 22 24,.mov 23 35]
def rightward := block [.mov 22 35,.mov 23 24]
def orient := fork (.le 28 29) leftward rightward
def scan (t : Table) := fetch ;;ₚ orient ;;ₚ lift (probe t)
def charge (t : Table) (w : Nat) := 13+firstFee t w

structure Packet (q : Query P) (x : Ctrl F P) (i : Nat) : Prop extends Fetched q x i where
  row : x.index 22=q.left i
  col : x.index 23=q.right i

theorem orientRun (sc : Scalars P) (h : Bank u q x) (d : Fetched q x i) :
    ∃ y, Runs sc u orient x y 4 ∧ Window x y ∧ y.index 30=x.index 30 ∧ Packet q y i := by
  cases e : q.rev with
  | false =>
    have a : test x (.le 28 29) := by rw [test,h.rev,h.zero,e];decide
    let y := after sc x [.mov 22 24,.mov 23 35]
    refine ⟨y,(Runs.yes a (straight sc u x [.mov 22 24,.mov 23 35]) rightward).mono (by decide),
      ⟨?_,fun _ _ _=>rfl,rfl,rfl⟩,rfl,⟨⟨d.raw,d.bit,d.score⟩,?_,?_⟩⟩
    · intro j hj;unfold Fixed at hj
      simp only [y,after,act];repeat rw [set_ne _ _ (by omega)]
    · change x.index 24=_;rw [Query.left,e];exact h.tip
    change x.index 35=_;rw [Query.right,e];exact d.raw
  | true =>
    have a : ¬test x (.le 28 29) := by rw [test,h.rev,h.zero,e];decide
    let y := after sc x [.mov 22 35,.mov 23 24]
    refine ⟨y,Runs.no a (straight sc u x [.mov 22 35,.mov 23 24]) leftward,
      ⟨?_,fun _ _ _=>rfl,rfl,rfl⟩,rfl,⟨⟨d.raw,d.bit,d.score⟩,?_,?_⟩⟩
    · intro j hj;unfold Fixed at hj
      simp only [y,after,act];repeat rw [set_ne _ _ (by omega)]
    · change x.index 35=_;rw [Query.left,e];exact d.raw
    change x.index 24=_;rw [Query.right,e];exact h.tip

theorem rawRun (sc : Scalars P) (b : Live t u s x) (d : Packet q x i)
    (hi : i<physical u.n) (ht : q.pivot<physical u.n) :
    ∃ y, Runs sc u (lift (probe t)) x y (firstFee t (width u.n)) ∧
      Window x y ∧ y.index 30=x.index 30 ∧ Packet q y i ∧ y.field 1=q.probe s i := by
  have l1 : (tape x).ix 22=q.left i := d.row
  have l2 : (tape x).ix 23=q.right i := d.col
  have hr : (tape x).ix 22<physical u.n := by rw [l1,Query.left];split <;> assumption
  have hc : (tape x).ix 23<physical u.n := by rw [l2,Query.right];split <;> assumption
  obtain ⟨m,run,h,v⟩ := StencilPivotBuild.lookup b (PortDispatch.capacity u.n) hr hc
  rw [l1,l2] at v
  let y := pack x m x.pc
  have eq (j : Nat) (low : 22≤j) : y.index j=x.index j := h.fixed _ (.inr (.inr low))
  refine ⟨y,liftRun sc u run,⟨?_,h.mem,rfl,rfl⟩,eq _ (by decide),⟨⟨(eq _ (by decide)).trans d.raw,
    (eq _ (by decide)).trans d.bit,?_⟩,(eq _ (by decide)).trans d.row,(eq _ (by decide)).trans d.col⟩,v⟩
  · intro j hj
    exact h.fixed _ (by unfold Saved;unfold Fixed at hj;omega)
  rw [←d.score]
  simp only [PriceBank.read,ptrs,Adr.atReg,eq 32 (by decide),eq 33 (by decide)]
  rfl

theorem scanRun (sc : Scalars P) (b : Live t u s x) (h : Ready u q x (i::ys))
    (hi : i<physical u.n) (ht : q.pivot<physical u.n) :
    ∃ y, Runs sc u (scan t) x y (charge t (width u.n)) ∧
      Window x y ∧ y.index 30=x.index 30+4 ∧ Packet q y i ∧ y.field 1=q.probe s i := by
  obtain ⟨a,p,f,step,d⟩ := fetchRun sc h hi
  obtain ⟨c,g,m,id,r⟩ := orientRun sc (f.bank h.bank) d
  obtain ⟨y,z,j,pos,k,v⟩ := rawRun sc ((f.trans m).returned b).buffer r hi ht
  exact ⟨y,(p.seq (g.seq z)).mono (by unfold charge;omega),(f.trans m).trans j,
    (pos.trans id).trans step,k,v⟩

#print axioms scanRun
end Seek
end PortGauge

