import PortChartGaugeFileHome
import PortShadowSlots

/-! Recover all controller-level signed cap inputs, not merely the numeric q data. The standing frame allows the descriptor list to change order while preserving each active price address. -/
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

variable {past : Nat→Nat}
open PortSignedCap (exclude)

structure Registers (x : Ctrl F P) (N R V d : Nat) : Prop where
  dst : x.index 83=out R N
  last : x.index 84=out R N+d
  null : x.index 85=zeroCell R N
  read : x.index 86=V+8*N
  write : x.index 87=out R N
  stop : x.index 88=V+8*N+4*d
  rst : x.index 89=V+8*N
  endAt : x.index 90=V+8*N+4*d
  clear : x.index (zeroCell R N)=0

def tag (n R : Nat) (a : ForestLine.Executable.Desk F P)
    (w : Books P) (ms : Nat→Option Nat) (k : Nat) :=
  ((ms (a.s.g.block (w.link k).1)).map (roleAt n R)).getD 0

structure Markers (x : Ctrl F P) (n R V : Nat) (w : Books P)
    (a : ForestLine.Executable.Desk F P) (ms : Nat→Option Nat) : Prop where
  low : ∀i,i<w.cs.reverse.length → V≤x.index (links V (physical n) i+1)
  flagged : ∀i (e : i<w.cs.reverse.length),
    x.index (x.index (links V (physical n) i+1))=tag n R a w ms w.cs.reverse[i]

structure Stage (x : Ctrl F P) (n R V : Nat) (w : Books P)
    (a : ForestLine.Executable.Desk F P) (ms : Nat→Option Nat)
    (f past : Nat→Nat) : Prop extends Home x n R V w f past where
  space : Space R V (roof n R) (physical n) w.cs.length
  words : PortRole.Words n R x a
  bounded : ∀i∈a.shelf.axes,i<physical n
  control : Registers x (physical n) R V w.cs.length
  pointer : Markers x n R V w a ms

theorem Stage.raw (a : Stage x n R V v₀ d₁ ms f past)
    (e : i<v₀.cs.reverse.length) :
    PortSignedCap.Card x v₀ d₁ ms n R (x.index 86+4*i)
      (priceAt V f v₀.cs.reverse[i]) v₀.cs.reverse[i] := by
  rw [a.control.read]
  have h:=a.address i e
  have b:=a.space.upper
  have p:=a.space.nonzero
  have l:=a.pointer.low i e
  exact ⟨by omega,by unfold PortRole.bank;omega,h.price,Nat.le_trans (by omega : 100≤V) l,
    a.pointer.flagged i e,h.left,h.right⟩

theorem Stage.bank (a : Stage x n R V v₀ d₁ ms f past) :
    PortSignedCap.Pack x v₀ d₁ ms n R (priceAt V f) ∧
    PortSignedCap.BankSafe x v₀ d₁ n R (priceAt V f) := by
  have z:=a.control
  have b:=a.space.upper
  have p:=a.space.nonzero
  have q:=a.space.length
  have d:=z.dst
  have l:=z.last
  have r:=z.null
  have j:=z.write
  have e:=z.read
  have m:=z.stop
  have cnt : v₀.cs.reverse.length=v₀.cs.length:=List.length_reverse
  unfold out at d l j
  unfold zeroCell at r
  have under (i : Nat) (s : i∈d₁.shelf.axes) : roleAt n R i<x.index 83 := by
    have k:=a.bounded i s
    unfold roleAt PortRole.bank;omega
  have upper (i : Nat) (s : i<v₀.cs.reverse.length) : V≤x.index (x.index 86+4*i+1) := by
    rw [e]
    exact a.pointer.low i s
  refine ⟨⟨⟨by omega,by omega,by omega,fun _ e=>a.raw e,?_,?_,?_,a.words⟩,
      by omega,by omega,by omega,by omega,by rw [z.null,z.clear],?_⟩,
    ⟨z.rst.trans z.read.symm,z.endAt.trans z.stop.symm,?_,?_,?_,?_,?_,
      by unfold PortRole.bank;omega,a.toHome.prices⟩⟩
  · intro i _ _ _ _;omega
  · intro i m _ _ _;have :=upper i m;omega
  · intro i m _ _ _;have :=under i m;omega
  · intro k mk
    have h:=a.data k mk
    have g:=(a.toHome.interval mk).1
    exact ⟨by omega,h.fee,h.name,by omega,by omega⟩
  · unfold PortSignedCap.publicIndex;omega
  · unfold PortSignedCap.publicIndex;omega
  · intro i _ _ _;omega
  · intro i m;have :=upper i m;omega
  intro i m;have :=under i m;omega

theorem Stage.layout (a : Stage x u.n R V v₀ d₁ ms f past) (lo : positions t u≤R) :
    PortSignedCap.Placement t u x R v₀ (priceAt V f) ∧
    PortShadow.Outside u.n R v₀ (priceAt V f) := by
  have s:=a.space.nonzero
  have h:=a.space.length
  have j:=a.space.upper
  refine ⟨⟨by rw [a.control.dst];exact Nat.le_refl _,?_,?_,?_,?_⟩,?_⟩
  · rw [a.control.last];unfold out;omega
  · rw [a.control.null];unfold zeroCell;omega
  · rw [a.control.null];unfold zeroCell;omega
  · intro k m;have :=(a.toHome.interval m).1;omega
  intro k m;have :=(a.toHome.interval m).1;unfold PortShadow.base;omega

theorem Stage.caps (a : Stage x n R V v₀ d₁ ms f past)
    (valid : ∀k∈v₀.cs,k+d<physical n/2) :
    Ink.Caps x v₀ (priceAt V f) (roof n R) (physical n) d := by
  obtain ⟨lower,gap,high⟩:=a.space.bounds
  have p:=a.space.nonzero
  have s:=a.space.length
  have h:=Nat.mul_le_mul_left (physical n) p
  rw [Nat.mul_comm (physical n) 64] at h
  refine ⟨?_,?_,fun k m=>(a.data k m).first,fun k m=>(a.data k m).second,?_,valid⟩
  · rw [a.control.stop];omega
  · intro k m;have :=(a.toHome.interval m).2.1;omega
  intro k m
  rw [(a.data k m).mask]
  have l:=(a.toHome.interval m).2.2
  exact ⟨by omega,by omega,(a.data k m).bits⟩

#print axioms Stage.bank
#print axioms Stage.layout
#print axioms Stage.caps

end Files
end Yard
end Trim
end PortGauge
