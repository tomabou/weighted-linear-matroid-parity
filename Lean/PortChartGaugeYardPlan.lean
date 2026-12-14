import PortChartGaugeYardFence

/-! Permanent control labels remain below the scan arena. Dynamic descriptors, including old q-slot aliases, live strictly before the handoff scratch. D and S use only the value tape; X and R use only the index tape. -/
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

def layout (t : Table) (u : Input F P) (R i j rows cols : Nat) : Region :=
  let N := physical u.n
  let T := roof u.n R
  let B := T+4*N
  let X := B+4*N
  let D := X
  let C := T+4*rows
  let Y := X+rows
  let J := B+7*i
  ⟨queueBase t u+N,endBox u.n R,T,C,C+4*cols,B,J,J+7*j,X,Y,Y+cols,
    X+2*N,D,D+2*N,queueBase t u,R+282*N⟩

variable [Field F] [DecidableEq F]
def allocate (t : Table) (u : Input F P) (R : Nat) (b : Proposal F (Lex P)) :=
  layout t u R b.old.length b.new.length (rack b).rows.length (rack b).cols.length

structure Fenced (t : Table) (u : Input F P) (R : Nat) (b : Proposal F (Lex P))
    (p : Region) : Prop where
  place : Placement t u b p
  strict : p.E<p.X
  backup : Backup.room (physical u.n) p (b.old++b.new).length
  bands : p.X+physical u.n≤p.R ∧ p.R+physical u.n*physical u.n=p.A
  low : control t u.n+17≤R
  stripes : PortStrips.output u.n R≤p.T
  shadow : p.old=R+282*physical u.n ∧ p.old+2*physical u.n≤p.B
  values : p.E≤p.D ∧ p.D+2*physical u.n=p.S ∧ p.S+2*physical u.n≤p.A
  fixed : R+560*physical u.n≤p.T
  copies : ∀ L Q, L≤2*physical u.n → Q≤physical u.n*physical u.n → used u.n R L Q≤vault u.n R
  spare : vault u.n R+16*(physical u.n*physical u.n)≤p.T
  upper : p.A+physical u.n≤limit u.n R

theorem Fenced.bound (p : Fenced t u R b p₀) (ar : Arena t u R x) :
    p₀.A ≤ x.index (header t+1) :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans p.upper ar.safe)

theorem allot (hn : 0<u.n) (lo : control t u.n+17≤R) (short : (rack b).axes.length≤physical u.n)
    (small : 2*(b.old++b.new).length≤physical u.n) :
    Fenced t u R b (allocate t u R b) := by
  have positive : 2≤physical u.n := by unfold physical;omega
  have q := gap R hn
  have right := fence R hn
  have fit : physical u.n*(b.old++b.new).length≤physical u.n*physical u.n :=
    Nat.mul_le_mul_left _ (by omega)
  have two := Nat.mul_le_mul_left (physical u.n) positive
  rw [Nat.mul_comm (physical u.n) 2] at two
  change ((rack b).rows++(rack b).cols).length≤physical u.n at short
  rw [List.length_append] at short
  rw [List.length_append] at small fit
  unfold endBox at right
  unfold allocate layout
  dsimp only
  refine ⟨⟨rfl,rfl,?_,rfl,rfl,?_,?_,rfl,rfl,?_,rfl,rfl,?_,?_,?_,?_,?_⟩,?_,?_,
    ⟨?_,?_⟩,lo,?_,⟨rfl,?_⟩,⟨?_,rfl,?_⟩,right.1,fun _ _ h m=>beforeVault R hn h m,q,?_⟩ <;>
    simp only [Backup.room,PortStrips.output,endBox,List.length_append] <;> omega

#print axioms allot
#print axioms Fenced.bound

end Yard
end Trim
end PortGauge
