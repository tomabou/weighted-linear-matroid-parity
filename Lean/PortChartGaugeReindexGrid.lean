import PortChartGaugeReindexRow

/-! The charged outer loop materializes exactly N² cells. It never mutates a buffered entry and uses no out-of-band dense copy. -/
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
namespace Reroll
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

open Deck (Addresses Geometry)
open Cache (upper lower)
variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}

def boot := block [.mov 26 2,.mov 27 24,.lit 29 0]
def grid (t : Table) := boot ;;ₚ loop (.le 1 29) (row t)
def gridFee (t : Table) (N w : Nat) := N*(rowFee t N w+2)+4

theorem gridBound (t : Table) (h : 0<N) (hw : 0<W) :
    gridFee t N W≤StencilPivotBuild.price t*(N*(N*W)) := by
  have a := StencilPivotBuild.chargedRead t hw
  have b : rowFee t N W+2+4≤N*(StencilPivotBuild.price t*W) := by
    have z := Nat.mul_le_mul_left N a
    unfold rowFee toll firstFee
    simp only [Nat.mul_add] at z ⊢
    omega
  have c := Nat.mul_le_mul_left N b
  rw [Nat.mul_add] at c
  rw [←Nat.mul_left_comm (StencilPivotBuild.price t) N W,
    ←Nat.mul_left_comm (StencilPivotBuild.price t) N (N*W)] at c
  unfold gridFee
  exact Nat.le_trans (by omega) c

variable [Field F]

structure Grid (s : Store F) (N : Nat) (rmap cmap : Nat→Nat)
    (x y : Ctrl F P) (i : Nat) : Prop where
  stable : Stable x y (x.index 2) (x.index 2+i*N)
  dest : y.index 26=x.index 2+i*N
  src : y.index 27=y.index 24+i
  done : y.index 29=i
  data : ∀a<i,∀j<N,y.field (x.index 2+a*N+j)=chart s N rmap cmap a j

variable [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem gridFirst (sc : Scalars P) (u : Input F P) (s : Store F)
    (N : Nat) (rmap cmap : Nat→Nat) (x : Ctrl F P) :
    ∃ y,Runs sc u boot x y 3 ∧ Grid s N rmap cmap x y 0 := by
  let y := after sc x [.mov 26 2,.mov 27 24,.lit 29 0]
  refine ⟨y,straight sc u x _,⟨?_,fun _ _ _=>rfl,rfl,rfl⟩,?_,rfl,rfl,fun _ h=>False.elim (by omega)⟩
  · intro k h;unfold protectedAt at h
    simp only [y,after,act];repeat rw [set_ne _ _ (by omega)]
  rw [Nat.zero_mul,Nat.add_zero];rfl

theorem gridNext (sc : Scalars P) (b : Live t u s x) (maps : Maps x (physical u.n) rmap cmap)
    (hi : i<physical u.n) (g : Grid s (physical u.n) rmap cmap x y i) :
    ¬test y (.le 1 29) ∧ ∃ z,Runs sc u (row t) y z (rowFee t (physical u.n) (width u.n)) ∧
      Grid s (physical u.n) rmap cmap x z (i+1) := by
  have d := dimensions b
  have dim : y.index 1=physical u.n := (g.stable.regs _ (by unfold protectedAt;decide)).trans d.2.2.2.1
  have z := g.stable.regs 2 (by unfold protectedAt;decide)
  obtain ⟨m,p,f,dst,src,pr,dat⟩ :=
    rowRun sc (g.stable.live b (Nat.le_refl _)) (maps.move g.stable) g.dest (by omega) g.src hi
  refine ⟨by rw [test,dim,g.done];omega,m,p,?_,?_,?_,by rw [pr,g.done],?_⟩
  · rw [Nat.succ_mul i,←Nat.add_assoc]
    exact g.stable.extend f (by omega) (by omega)
  · rw [Nat.succ_mul i,←Nat.add_assoc,dst]
  · rw [src,g.src,f.regs _ (by unfold protectedAt;decide)];omega
  intro a ha j hj
  by_cases e : a=i
  · subst a;exact dat _ hj
  have lt : a*(physical u.n)+physical u.n≤i*(physical u.n) := by
    rw [←Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [f.field _ (by omega) (by omega)]
  exact g.data a (by omega) _ hj

theorem gridRun (sc : Scalars P) (b : Live t u s x) (maps : Maps x (physical u.n) rmap cmap) :
    ∃ y,Runs sc u (grid t) x y (gridFee t (physical u.n) (width u.n)) ∧
      Grid s (physical u.n) rmap cmap x y (physical u.n) := by
  obtain ⟨v,p,g⟩ := gridFirst sc u s (physical u.n) rmap cmap x
  let I (i : Nat) (y : Ctrl F P) := Grid s (physical u.n) rmap cmap x y i
  have stop (y : Ctrl F P) (r : I (physical u.n) y) : test y (.le 1 29) := by
    have d : x.index 1=physical u.n := b.live.factors.dim
    rw [test,r.stable.regs _ (by unfold protectedAt;decide),r.done,d];omega
  obtain ⟨m,q,h⟩ := iterate I g (fun _ l _ r=>gridNext sc b maps l r) stop
  exact ⟨m,(p.seq q).mono (by unfold gridFee;omega),h⟩

#print axioms gridRun
#print axioms gridBound
end Reroll
end PortGauge

