import PortChartGaugeForgeRecast

/-! A full replacement of arbitrary simultaneous marks in linear time. This uses exactly the network anchor law and a literal indexed plan; no per-mark slot-gather hypothesis. -/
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

namespace Forge
open PortArm (Slots)
open PortRoster.Stem (encode)
variable {func : Nat→Nat}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

open PortChart.Exit (Network)

theorem donors (p : Plan t u R x rr d₁) (w : Network u d₁ ms v₁) :
    Donors (PortScanArena.mark u.n R) (physical u.n) (PortRole.bank u.n R) d₁.s.g.block ms := by
  have lo:=p.space.legal
  have n : 64≤physical u.n:=by unfold physical;omega
  refine ⟨by unfold PortScanArena.mark;omega,by unfold PortRole.bank;omega,
    fun k i h=>(w.marks k i h).2.1,fun k _ i h=>p.bound i (w.marks k i h).1⟩

theorem reset (sc : Scalars P) (p : Plan t u R x rr d₁)
    (tags : Tagged (PortScanArena.mark u.n R) (physical u.n) x ms)
    (w : Network u d₁ ms v₁)
    (reg : Registry x (physical u.n) R (vault u.n R) v₀.cs.length)
    (h : Home x u.n R (vault u.n R) v₀ f past) :
    ∃y,Runs sc u (cmd t) x y (2200*physical u.n) ∧
      Preserves x y (vault u.n R) (physical u.n) ∧
      Mirror y (physical u.n) (PortRole.bank u.n R) (vault u.n R) ms := by
  have hn:=Nat.lt_of_lt_of_le p.space.legal.1 p.space.legal.2
  have s₁:=space hn h.short R
  have n:=s₁.nonzero
  have high:=s₁.upper
  have d:=donors p w
  obtain ⟨v,b,g,l⟩:=locateRun sc p.space p.arena p.size reg s₁
  have a:=p.dir.slots
  have slots : Slots (PortScanArena.mark u.n R) (physical u.n) v d₁.s.g.block:=
    ⟨a.bounded,fun i e=>(g.same _ (by unfold slot PortScanArena.mark;omega)).trans (a.addr i e),
      fun i e=>(g.same _ (by unfold slot PortScanArena.mark;omega)).trans (a.name i e)⟩
  have q : Tagged (PortScanArena.mark u.n R) (physical u.n) v ms :=
    fun i e=>(g.same _ (by unfold PortArm.Donor.bank PortScanArena.mark;omega)).trans (tags i e)
  obtain ⟨y,r,k,m⟩:=convertRun sc u d slots q l (by unfold PortScanArena.mark;omega)
  refine ⟨y,(b.seq r).mono ?_,⟨fun _ z h₁=>(k.same _ z h₁).trans (g.same _ z),
    k.field.trans g.field,k.val.trans g.val,k.res.trans g.res⟩,m⟩
  unfold locateFee readFee PortScanMeta.fee pointsFee;omega

theorem readyRun (sc : Scalars P) (p : Plan t u R x rr d₁) (live : Live t u s x)
    (tags : Tagged (PortScanArena.mark u.n R) (physical u.n) x ms)
    (w : Network u d₁ ms v₀)
    (reg : Registry x (physical u.n) R (vault u.n R) v₀.cs.length)
    (h : Home x u.n R (vault u.n R) v₀ f past) :
    ∃y,Runs sc u (cmd t) x y (2200*physical u.n) ∧
      Safe x y R (vault u.n R) (physical u.n) ∧
      Ready t u R y s rr v₀ d₁ ms f past := by
  have hn:=Nat.lt_of_lt_of_le p.space.legal.1 p.space.legal.2
  have sp:=space hn h.short R
  obtain ⟨y,r,g,q⟩:=reset sc p tags w reg h
  have f₀:=g.safe R sp.nonzero
  have plan:=f₀.plan sp p
  exact ⟨y,r,f₀,plan,f₀.live sp p.arena live,f₀.tags sp tags,g.register sp reg,
    g.home sp h,sp,plan.dir,fun i e=>p.bound _ (w.axes e).1,q⟩

#print axioms readyRun
#print axioms reset
end Forge

end Repair

end Files
end Yard
end Trim
end PortGauge
