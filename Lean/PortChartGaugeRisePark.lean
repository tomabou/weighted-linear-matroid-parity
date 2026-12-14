import PortChartGaugeRiseMotion
import PortStripsFireGap

/-! Transfer from fenced pressure-free operations, including post-release plan changes and separately measured q writes. -/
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

namespace Repair
variable {a' b' t' m' h' n' : Nat} {ptr orig aux : Nat→Nat} {α : Ctrl F P}

open PortRefresh (Plan)
open PortArm.Donor (Tagged)
open ForestLine.Executable (Desk)
open PortSignedCap (Advanced)
variable {rr : PortRoster.Roster} {v₁ : Books P} {ms₁ : Nat→Option Nat}
set_option linter.unusedSectionVars false


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

open PortStrips (Parked InPark)
variable {r₁ : PortRoster.Roster} {d₂ : Desk F P}

theorem Ready.updated (a : Ready t u R x s rr v₀ d₁ ms f past)
    (still : ∀i,InPark u.n R i→y.index i=x.index i)
    (p : Plan t u R y r₁ d₂) (b : Live t u s₂ y)
    (m : Tagged (PortScanArena.mark u.n R) (physical u.n) y ms)
    (e : Retained v₀ v₁)
    (fees : ∀k∈v₀.cs,Deck.value y (priceAt (vault u.n R) f k)=v₁.q k) :
    Ready t u R y s₂ r₁ v₁ d₂ ms f past := by
  have z:=a.bank.space.nonzero
  have size:=Nat.mul_le_mul_left (physical u.n) z
  rw [Nat.mul_comm (physical u.n) 64] at size
  have j (i : Nat) (l : R+296*physical u.n≤i) (hi : i<R+312*physical u.n) :=
    still i (.inl ⟨l,hi⟩)
  have g:=a.reg
  refine ⟨p,b,m,?_,charged a.bank.toHome e
      (fun i l hi=>still i (.inr ⟨l,by omega⟩)) fees,
    by rw [e.order];exact a.bank.space,p.dir,?_,a.bank.keys.move ?_⟩
  · rw [e.order]
    exact ⟨(j _ (by unfold rootCell;omega) (by unfold rootCell;omega)).trans g.base,
      (j _ (by unfold rootCell;omega) (by unfold rootCell;omega)).trans g.endAt⟩
  · intro k mk
    rw [e.order] at mk
    rw [(e.old _ mk).1];exact a.bank.link _ mk
  intro i l hi
  exact still i (.inr ⟨by unfold mirror at l;omega,by omega⟩)

theorem Ready.parked (a : Ready t u R x s rr v₀ d₁ ms f past)
    (st : Parked u.n R x y)
    (p : Plan t u R y r₁ d₂) (b : Live t u s₂ y)
    (m : Tagged (PortScanArena.mark u.n R) (physical u.n) y ms) :
    Ready t u R y s₂ r₁ v₀ d₂ ms f past := by
  refine a.updated (fun i hi=>(st _ hi).1) p b m ⟨rfl,fun _ _=>⟨rfl,rfl⟩⟩ ?_
  intro j mj
  have z:=a.bank.space.nonzero
  have size:=Nat.mul_le_mul_left (physical u.n) z
  rw [Nat.mul_comm (physical u.n) 64] at size
  obtain ⟨l,r,_⟩:=a.bank.interval mj
  have price:=a.bank.data _ mj
  change Deck.value y (priceAt (vault u.n R) f j)=_
  rw [←price.fee,Deck.value,Deck.value,
    (st _ (.inr ⟨by omega,by omega⟩)).2,(st _ (.inr ⟨by omega,by omega⟩)).2]

#print axioms Ready.updated
#print axioms Ready.parked

end Repair

end Files
end Yard
end Trim
end PortGauge
