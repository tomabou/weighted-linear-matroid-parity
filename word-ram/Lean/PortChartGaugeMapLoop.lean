import PortChartGaugeMapCell

/-! The two maps are generated in two ordinary N-step sweeps with a shared archive, before their destination is reused for the gauge search cells. -/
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

open PortSlotBijection (swap)
open StencilPivotQueue (Pairs words)
open Form (Patch Raw)
variable {us : Pairs} {Y Z : Nat}

variable {side : Bool}

structure Part (x y : Ctrl F P) (N T : Nat) (ys : List Nat) (us : Pairs) (i : Nat) : Prop where
  patch : Patch x y T (T+i)
  count : y.index 28=i
  dst : y.index 27=T+i
  data : ∀j<i,y.index (T+j)=routed N ys us j

def prepare (side : Bool) := block [.mov 27 (destReg side),.lit 28 0]
def sweep (side : Bool) := prepare side ;;ₚ loop (.le 1 28) (mapCell side)
def sweepFee (N L q : Nat) := N*(cellCost L q+2)+3
def both := sweep true ;;ₚ sweep false
def bothFee (N R C q : Nat) := sweepFee N R q+sweepFee N C q

theorem bothBound (size : i+j≤N) (paid : k≤N) (pos : 0<N) :
    bothFee N i j k≤59*N*N := by
  have lim : cellCost i k+2+(cellCost j k+2)≤53*N := by unfold cellCost;omega
  have a := Nat.mul_le_mul_left N lim
  rw [Nat.mul_add,Nat.mul_left_comm N 53] at a
  have b := Nat.le_mul_of_pos_right N pos
  unfold bothFee sweepFee
  rw [Nat.mul_assoc];omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem sweepRun (sc : Scalars P) (u : Input F P) (s : Source x side N B Y ys us)
    (dst : x.index (destReg side)=T) (l : B+2*us.length≤T) (m : T+N≤Y) :
    ∃ y,Runs sc u (sweep side) x y (sweepFee N ys.length us.length) ∧
      Patch x y T (T+N) ∧ ∀i<N,y.index (T+i)=routed N ys us i := by
  let z := setI (setI x 27 (x.index (destReg side))) 28 0
  have p : Runs sc u (prepare side) x z 2 := straight sc u x [.mov 27 (destReg side),.lit 28 0]
  have lo := s.low
  have low : 49≤T := by omega
  let I (i : Nat) (y : Ctrl F P) := Part x y N T ys us i
  have init : I 0 z := by
    refine ⟨⟨?_,rfl,rfl,rfl⟩,rfl,dst,fun _ f=>False.elim (by omega)⟩
    intro i h _
    unfold Form.fixed at h;unfold z;rw [set_ne _ _ (by omega),set_ne _ _ (by omega)]
  have go (i : Nat) (hi : i<N) (y : Ctrl F P) (g : I i y) :
      ¬test y (.le 1 28) ∧ ∃ v,Runs sc u (mapCell side) y v (cellCost ys.length us.length) ∧
        I (i+1) v := by
    have before := s.move g.patch l (by omega)
    obtain ⟨v,q,h,a,b,c⟩ := mapCellRun sc u before g.count g.dst (by omega)
    refine ⟨by rw [test,before.dim,g.count];omega,v,q,g.patch.append h (by omega) (by omega),
      a,b,?_⟩
    intro j hj
    by_cases f : j=i
    · subst j;exact c
    rw [h.high (i:=T+j) (by omega) (by omega)]
    exact g.data _ (by omega)
  have stop (y : Ctrl F P) (g : I N y) : test y (.le 1 28) := by
    rw [test,g.patch.low low (by decide) (by decide),s.dim,g.count];omega
  obtain ⟨y,q,h⟩ := iterate I init go stop
  exact ⟨y,(p.seq q).mono (by unfold sweepFee;omega),h.patch,h.data⟩

theorem bothRun (sc : Scalars P) (u : Input F P)
    (r : Source x true N B X rs us) (c : Source x false N B Y cs us)
    (dst : x.index 24=T) (dst' : x.index 25=T+N)
    (l : B+2*us.length≤T) (m : T+2*N≤X) (n : X≤Y) :
    ∃ y,Runs sc u both x y (bothFee N rs.length cs.length us.length) ∧
      Patch x y T (T+2*N) ∧ Maps y N (routed N rs us) (routed N cs us) := by
  have lo := r.low
  have low : 49≤T := by omega
  obtain ⟨v,p,h,a⟩ := sweepRun sc u r dst l (by omega)
  obtain ⟨y,q,f,b⟩ := sweepRun sc u (c.move h l (by omega))
    ((h.low low (by decide) (by decide)).trans dst') (by omega) (by omega)
  have g : Patch x y T (T+2*N) := (h.append f (by omega) (by omega)).widen (by omega) (by omega)
  have e : y.index 24=T := (g.low low (by decide) (by decide)).trans dst
  have d : y.index 25=T+N := (g.low low (by decide) (by decide)).trans dst'
  refine ⟨y,p.seq q,g,by omega,by omega,?_,?_⟩
  · intro i hi;rw [e,f.high (i:=T+i) (by omega) (by omega)];exact a i hi
  intro j hj;rw [d];exact b j hj

#print axioms bothRun
#print axioms bothBound
end Reroll
end PortGauge

