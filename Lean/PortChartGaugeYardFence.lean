import PortChartGaugeTrimClose
import PortWorldCapacity

/-! A strict high-address fence for one physical handoff. Leaves the dynamic clone arena and the N-word continuation stripe disjoint from the card, coordinate and mask arrays. -/
namespace PortGauge
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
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

set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace Trim
variable {F P : Type} {u : Input F P} {t : Table} {d r : Nat} {x y z : Ctrl F P}
    {i j k n p : Nat} {ys : List Nat} {H : Nat→Bool} {rev : Bool} {s s₂ : Store F}
    {l : Nat} {a : Recipe .rect (2*l) (4*l+1)}

open PortChart.Replay (Untouched hop jumped hopRun)
open Seek (Query Ready Bank Cells)
variable {K A B J M N R E W : Nat} {q : Query P}


variable {S D L V U X T C : Nat} {rs cs xs : List Nat}

variable {rmap cmap : Nat→Nat} {dest : Nat} {mat : Nat→Nat→F}


open Deck (Gap key)
open Form (Raw Patch)
open Reroll (Item control Same routed)
variable {Z Y : Nat} {fs : Nat→Nat→Bool} {ks : List Nat}

open ForestLine.Executable (Proposal)
open PortChart.Exit (Harvest Annotated rack reserve)
open PortBatchArchive (Banks)
open PortChart.Exit.Reopen (tip)
open PortChart.Exit.Reopen.Gauge (row)
open PortChart.Exit.Reopen.Gauge.Device (rotate)
open StencilPivotQueue (Pairs)
open StencilClipSpec (agrees)
open ParityPriceDigits (count)
open ParityPrice (Lex)
open ParityPeelPass (Gate)
variable {h : Harvest F P} {S₀ : Labels} {B₀ N₀ : List Nat}
   {v : PortPrefix.Book F P} {r₀ : PortRoster.Roster} {xs₀ : Pairs} {d₀ : PortPivot.Bid}
   {resume : Nat} {w : Ctrl F P} {p₀ : Region} {b : Proposal F (Lex P)}

namespace Yard
open PortScanSort (levels)
open PortScanArena (Arena limit)
open PortFreshBank (top)
variable {R₀ Q : Nat}


def pulse (N w : Nat) := N*(N*(w*896))
def roof (n R : Nat) := R+pulse (physical n) (width n)
def vault (n R : Nat) := R+880*(physical n*(physical n*width n))
def endBox (n R : Nat) := roof n R+10*physical n+physical n*physical n

def used (n R L Q : Nat) :=
  R+560*physical n+L*(8*levels (physical n)+4*levels (physical n))+
    Q*(4*levels (physical n))+4*levels (physical n)

theorem facts (hn : 0<n) :
    physical n≤physical n*(physical n*width n) ∧
    physical n*physical n≤physical n*(physical n*width n) ∧
    width n≤physical n*(physical n*width n) ∧
    physical n*width n≤physical n*(physical n*width n) := by
  have m : 0<physical n := Nat.mul_pos (by decide : 0<64) hn
  have s := FiveBound.width_pos hn
  have a : physical n≤physical n*physical n := Nat.le_mul_of_pos_right _ m
  have b : physical n*physical n≤physical n*(physical n*width n) := by
    rw [←Nat.mul_assoc];exact Nat.le_mul_of_pos_right _ s
  have v : width n≤physical n*(physical n*width n) := by
    rw [←Nat.mul_assoc];exact Nat.le_mul_of_pos_left _ (Nat.mul_pos m m)
  exact ⟨Nat.le_trans a b,b,v,Nat.le_mul_of_pos_left _ m⟩

theorem pulseEq (N w : Nat) : pulse N w=896*(N*(N*w)) := by
  rw [pulse,Nat.mul_comm w 896,Nat.mul_left_comm N 896,Nat.mul_left_comm N 896]

theorem beforeVault (R : Nat) (hn : 0<n) (hl : L≤2*physical n) (hq : Q≤physical n*physical n) :
    used n R L Q≤vault n R := by
  let M := physical n
  have d := Nat.le_trans (PortScanLane.height (Nat.le_refl M)) (PortBill.levels hn)
  have a := facts hn
  change L≤2*M at hl
  change Q≤M*M at hq
  have lanes := Nat.mul_le_mul hl (show 8*levels M+4*levels M≤120*width n by omega)
  have work := Nat.mul_le_mul hq (show 4*levels M≤40*width n by omega)
  rw [Nat.mul_mul_mul_comm,Nat.mul_assoc 2 120] at lanes
  rw [Nat.mul_left_comm (M*M) 40, Nat.mul_assoc M M] at work
  unfold used vault
  unfold M at *
  omega

theorem gap (R : Nat) (hn : 0<n) :
    vault n R+16*(physical n*physical n)≤roof n R := by
  have a := facts hn
  unfold vault roof
  rw [pulseEq]
  omega

theorem clones (R : Nat) (hn : 0<n) (hl : L≤2*physical n) (hq : Q≤physical n*physical n) :
    used n R L Q≤roof n R := by
  have x := beforeVault R hn hl hq
  have f := gap R hn
  omega

theorem fence (R : Nat) (hn : 0<n) :
    R+560*physical n≤roof n R ∧
    endBox n R≤limit n R-physical n ∧
    limit n R-physical n+physical n=limit n R := by
  have f := facts hn
  have q : PortScanGrow.capacity (physical n) (width n)=
      1024*(physical n*(physical n*width n)) := by
    rw [PortScanGrow.capacity,PortScanGrow.factor,Nat.mul_comm (width n) 1024,
      Nat.mul_left_comm (physical n) 1024,Nat.mul_left_comm (physical n) 1024]
  unfold limit endBox roof
  rw [q,pulseEq]
  omega

theorem above (a : Arena t u R x) :
    PortFreshBank.top t u+8≤roof u.n R := Nat.le_trans a.above (Nat.le_add_right _ _)

theorem under (a : Arena t u R x) (hn : 0<u.n) :
    endBox u.n R+physical u.n≤x.index (header t+1) := by
  obtain ⟨_,g,p⟩:=fence R hn
  have z := a.safe
  omega

#print axioms clones
#print axioms fence
#print axioms under

end Yard
end Trim
end PortGauge
