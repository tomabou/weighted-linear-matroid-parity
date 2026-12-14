import PortChartGaugeRiseRearm

/-! Combined capture, key scan, roster lookup, and issue of one fresh slot. All persistent high memory except this slot and its one new descriptor is framed. -/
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
open PortSeat (Locator freshMask table)
variable {rr : PortRoster.Roster} {v₁ : Books P} {ms₁ : Nat→Option Nat}
namespace Rise
variable {m r' b k₁ v₁' prim raw p₁ t₀ : Nat} {x₀ : Ctrl F P}

open PortSeat (ownerIndex)
def openCard (t : Table) := ((begin t ;;ₚ fix) ;;ₚ inform) ;;ₚ write
def cmd (t : Table) := openCard t ;;ₚ rescan t 1
def openFee (N : Nat) := ((beginFee N+(fociFee N+1))+informFee N)+writeFee N

theorem costed (pos : 64≤N) : openFee N+rescanFee N 1≤4000*N := by
  unfold openFee beginFee fociFee informFee writeFee rescanFee recallFee warmFee markerFee
    readFee PortScanMeta.fee fee
  omega

theorem Entered.prefix (e : Untouched x y 10 48) (b : Entered y z n R V d j k v₁) :
    Entered x z n R V d j k v₁ :=
  ⟨fun _ l a h=>(b.frame _ l a h).trans (e.same _ (by omega)),
   fun i h=>(b.val _ h).trans (congrFun e.val i),b.field.trans e.field,b.res.trans e.res,
   b.stop,b.saved,b.bind⟩

theorem Entered.safe (b : Entered x y n R V d j k v₁)
    (s : Space R V T (physical n) d) (short : d<physical n) :
    Safe x y R V (physical n) := by
  have a:=s.nonzero
  have hi:=s.upper
  have v : ownerIndex (physical n) k<physical n:=by unfold ownerIndex;omega
  have lim :=s.bounds
  refine ⟨?_,b.field,?_,b.res⟩
  · rintro i ⟨e,_,f⟩
    unfold tail at f
    exact b.frame _ e (by unfold slots;omega) (by unfold links;omega)
  intro i e
  exact b.val _ (by unfold slots;omega)

theorem Entered.registry (b : Entered x y n R V d j k v₁)
    (s : Space R V T (physical n) d) (reg : Registry x (physical n) R V d) :
    Registry y (physical n) R V d := by
  have a:=s.nonzero
  have hi:=s.upper
  have keep (i : Nat) (l : i=rootCell R (physical n) ∨ i=rootCell R (physical n)+1) :=
    b.frame i (by unfold rootCell at l;omega)
      (by unfold rootCell at l;unfold slots;omega)
      (by unfold rootCell at l;unfold links;omega)
  exact ⟨(keep _ (.inl rfl)).trans reg.base,(keep _ (.inr rfl)).trans reg.endAt⟩

theorem Entered.mirrorOld (b : Entered x y n R V d j k v₁)
    (s : Space R V T (physical n) d) (short : d<physical n)
    (p : Mirror x (physical n) U V ms) : Mirror y (physical n) U V ms := by
  have a:=s.nonzero
  have hi:=s.upper
  have v : ownerIndex (physical n) k<physical n:=by unfold ownerIndex;omega
  apply p.move
  intro i l h
  unfold mirror at l
  exact b.frame _ (by omega) (by unfold slots;omega) (by unfold links;omega)

theorem preserve (a : Untouched x y 10 48) (b : Untouched y z 10 48) :
    Untouched x z 10 48 :=
  ⟨fun _ e=>(b.same _ e).trans (a.same _ e),b.field.trans a.field,
    b.val.trans a.val,b.res.trans a.res⟩


set_option linter.unusedSectionVars false

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
    {sc : Scalars P}

theorem openCardRun (sc : Scalars P) (p : Plan t u R x rr d₁)
    (reg : Registry x (physical u.n) R (vault u.n R) v₀.cs.length)
    (h : Home x u.n R (vault u.n R) v₀ f past)
    (point : Locator x u.n R) (tip : 2*k+1<physical u.n)
    (stored : x.index (R+55*physical u.n)=2*k)
    (link : v₁.link (fresh v₀)=orient (rr (2*k)) k)
    (short : v₀.cs.length<physical u.n) (zero : v₁.q (fresh v₀)=0)
    (bits : ∀i<physical u.n,x.index (freshMask u.n R k+i)=(v₁.sets (fresh v₀) i).toNat) :
    ∃y,Runs sc u (openCard t) x y (openFee (physical u.n)) ∧
      Entered x y u.n R (vault u.n R) v₀.cs.length (fresh v₀) k v₁ := by
  have hn:=Nat.lt_of_lt_of_le p.space.legal.1 p.space.legal.2
  have sp:=space hn h.short R
  have pos:=sp.nonzero
  have upper:=sp.upper
  obtain ⟨a,b,g,w⟩:=beginRun sc p.space p.arena p.size reg h sp
  obtain ⟨m,c,h₁,s⟩:=fixRun sc w ((g.same _ (by omega)).trans stored) pos
  have hold:=preserve g h₁
  have safe:=Safe.untouched hold R (vault u.n R) (physical u.n)
  obtain ⟨v,q,h₂,z⟩:=informRun sc s (safe.locator sp point)
    (safe.plan sp p).encoded tip link
  have same:=preserve hold h₂
  have live (i : Nat) (b : i<physical u.n) :
      v.index (freshMask u.n R k+i)=(v₁.sets (fresh v₀) i).toNat:=
    (same.same _ (by unfold freshMask PortSeat.headMasks;omega)).trans (bits i b)
  have ends : (v₁.link (fresh v₀)).1<physical u.n ∧ (v₁.link (fresh v₀)).2<physical u.n:=by
    rw [link,orient];split <;> exact ⟨by dsimp;omega,by dsimp;omega⟩
  obtain ⟨y,r,done⟩:=writeRun sc u z sp short tip zero ends.1 ends.2 live
  exact ⟨y,((b.seq c).seq q).seq r,Entered.prefix same done⟩

#print axioms openCardRun
#print axioms costed

end Rise

end Repair

end Files
end Yard
end Trim
end PortGauge
