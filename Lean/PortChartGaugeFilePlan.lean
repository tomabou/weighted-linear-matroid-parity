import PortChartGaugeYardVault
import PortPackInk
import PortShadowDispatch

/-! The cap archive is reusable *per physical epoch*. Physical slot order is the stable traversal order, not the logical cut number. The previous ID is explicitly retained as a separate word. -/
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

namespace Files
open PortChart.Exit (Books)
open PortChart.Exit.Compact (Alias ledger)
open PortArm (owner slot Directory)
open PortRole (bank)
open PortScanArena (mark)
open PortSignedCap (roleAt)
open PortGauge.Trim.Pack (Stamped Seal)
variable {F₀ D₀ S₁ M₁ C₁ R₁ Q₁ H₀ T₀ : Nat} {v₀ : Books P}
    {a₀ b₀ : Alias} {d₁ : ForestLine.Executable.Desk F P} {f : Nat→Nat}
    {ms : Nat→Option Nat}

def slots (V i : Nat) := V+8*i
def links (V N i : Nat) := V+8*N+4*i
def mirror (V N : Nat) := V+14*N
def masks (V N i : Nat) := V+16*N+N*i
def tail (V N : Nat) := V+3*(N*N)
def out (R N : Nat) := R+296*N
def zeroCell (R N : Nat) := R+297*N
def rootCell (R N : Nat) := R+298*N

structure Space (R V T N d : Nat) : Prop where
  nonzero : 64≤N
  length : d≤N
  bucket : out R N+d≤zeroCell R N
  output : zeroCell R N<rootCell R N
  reserved : rootCell R N+8≤R+304*N
  upper : R+312*N≤V
  stream : slots V d≤links V N 0
  safe : links V N d≤mirror V N
  direct : mirror V N+N≤masks V N 0
  stripe : masks V N d≤tail V N
  retained : tail V N+N*N≤V+6*(N*N)
  aliases : V+12*(N*N)≤T-2*(N*N)
  routes : T-2*(N*N)+2*(N*N)=T

theorem space {d : Nat} (pos : 0<n) (short : d≤physical n) (R : Nat) :
    Space R (vault n R) (roof n R) (physical n) d := by
  let N:=physical n
  have lo : 64≤N:=by unfold N physical;omega
  have w:=FiveBound.width_pos pos
  have room:=gap R pos
  have h:=Nat.mul_le_mul_left N lo
  have f:=Nat.mul_le_mul_left N (Nat.le_mul_of_pos_right N w)
  have q:=Nat.mul_le_mul_left N short
  rw [Nat.mul_comm N 64] at h
  have mid : R+312*N≤vault n R:=by unfold vault;unfold N at *;omega
  unfold N at *
  constructor <;> (try dsimp only [out,zeroCell,rootCell,slots,links,mirror,masks,tail,Nat.mul_zero]) <;> omega

theorem Space.bounds (a : Space R V T N d) :
    R+312*N≤V ∧ V+16*N+N*N≤V+3*(N*N) ∧ V+3*(N*N)≤T := by
  have lo:=a.nonzero
  have h:=Nat.mul_le_mul_left N lo
  rw [Nat.mul_comm N 64] at h
  have g:=a.aliases
  exact ⟨a.upper,by omega,by omega⟩

structure SealAt (x : Ctrl F P) (N J D A : Nat) (w : Books P) (k o : Nat) : Prop where
  prior : x.index D=o
  links : (if x.index (J+2)=0 then (x.index (J+5),x.index (J+6))
    else (x.index (J+6),x.index (J+5)))=w.link k
  name : x.index (J+4)=k
  mask : x.index (J+3)=A
  fee : Deck.value x J=w.q k
  bits : ∀i<N,x.index (A+i)=(w.sets k i).toNat

theorem readSeal (a : Seal x N J D A v₀ a₀ b₀ k) (m : k∈v₀.cs) :
    SealAt x N J D A (ledger a₀ b₀ v₀) (b₀.put k) k :=
  ⟨a.name,a.link m,a.key,a.ptr,a.fee,a.bits⟩

structure Saved (x : Ctrl F P) (N S M T U : Nat) (w : Books P) (k o : Nat) : Prop where
  first : x.index S=(w.link k).1
  second : x.index (S+1)=(w.link k).2
  name : x.index (S+2)=k
  mask : x.index (S+3)=M
  history : x.index (S+4)=o
  vertex : x.index (S+5)=slot T (w.link k).1
  left : x.index (S+6)=U+(w.link k).1
  right : x.index (S+7)=U+(w.link k).2
  fee : Deck.value x S=w.q k
  bits : ∀i<N,x.index (M+i)=(w.sets k i).toNat

#print axioms space
#print axioms readSeal

end Files
end Yard
end Trim
end PortGauge
