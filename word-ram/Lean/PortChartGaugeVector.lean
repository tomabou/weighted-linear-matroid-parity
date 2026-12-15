import PortChartGaugeDataset

/-! A whole N-coordinate sweep. Its cost is independent of the input weights, including the number and sizes of perturbation digits. -/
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
namespace Cache
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}

open Deck (value)
open ParityPrice (Lex)
variable {S D L : Nat} {init on : Bool}

def begin := block [.mov 13 16,.mov 14 16,.inc 14,.inc 14,.lit 15 0]
def vector (init : Bool) := begin ;;ₚ loop (.le 1 15) (body init)
def fee (N : Nat) := N*25+6
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P}

theorem beginRun (sc : Scalars P) (u : Input F P) (init : Bool) (H : Nat→Bool)
    (src : x.index 12=D) (dst : x.index 16=S) (mask : x.index 17=R) :
    ∃ y,Runs sc u begin x y 5 ∧ Slice init H D S R x y 0 := by
  let ops : List Atom := [.mov 13 16,.mov 14 16,.inc 14,.inc 14,.lit 15 0]
  let y := after sc x ops
  refine ⟨y,straight sc u x ops,⟨?_,rfl,rfl,fun _ _=>rfl⟩,?_,?_,?_,rfl,mask,fun _ m=>False.elim (by omega)⟩
  · intro i hi;unfold fixed at hi
    simp only [y,ops,after,act]
    repeat rw [set_ne _ _ (by omega)]
  · change x.index 12=_
    rw [src,source,Nat.zero_mul,Nat.add_zero]
  · change x.index 16=_
    rw [dst];rfl
  change x.index 16+2=_
  rw [dst];rfl

theorem vectorRun (sc : Scalars P) (u : Input F P) (s : Supply init H D S R N x)
    (src : x.index 12=D) (dst : x.index 16=S) (mask : x.index 17=R) :
    ∃ y,Runs sc u (vector init) x y (fee N) ∧ Slice init H D S R x y N := by
  obtain ⟨m,p,c⟩ := beginRun sc u init H src dst mask
  have dim {i : Nat} {y : Ctrl F P} (b : Slice init H D S R x y i) : y.index 1=N :=
    (b.frame.ix _ (by unfold fixed;decide)).trans s.n
  have main : ∃ y,Runs sc u (loop (.le 1 15) (body init)) m y (N*(23+2)+1) ∧
      Slice init H D S R x y N := by
    apply iterate (fun i y=>Slice init H D S R x y i) c
    · intro i hi y b
      have low := s.anti _ hi
      have safe : y.index 12+2≤y.index 13 := by rw [b.cursor,b.plus,upper];omega
      have adj : y.index 14=y.index 13+2 := by rw [b.minus,b.plus];rfl
      have zero := (b.frame.ix 20 (by unfold fixed;decide)).trans s.zero
      have bit (e : init=false) : y.index (y.index 17)=(H i).toNat := by
        have lo := s.lo
        rw [b.mask,b.frame.ix _ (by unfold fixed;omega),s.bit e i hi]
      obtain ⟨z,q,h⟩ := bodyRun sc u safe adj zero (fun e=>s.fresh e _ hi) bit
      exact ⟨by rw [test,dim b,b.count];omega,z,q,b.extend low h⟩
    intro y b
    rw [test,dim b,b.count];omega
  obtain ⟨y,q,g⟩ := main
  exact ⟨y,(p.seq q).mono (by unfold fee;omega),g⟩

#print axioms vectorRun
end Cache
end PortGauge

