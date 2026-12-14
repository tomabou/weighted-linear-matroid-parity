import PortChartGaugeRiseErase
import PortChartGaugeRiseInform

/-! Write a single disjoint slot and its descriptor. Prices in every pre-existing slot remain untouched and the mask is consumed from the verified prior growth pass. -/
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
def write := ((location ;;ₚ aim) ;;ₚ erase) ;;ₚ issue
def writeFee (N : Nat) := 34*N+48

def changed (x y : Ctrl F P) (S F₀ : Nat) :=
  ∀i,(i<10 ∨ 49≤i)→ i<S ∨ S+8≤i → i<F₀ ∨ F₀+4≤i → y.index i=x.index i

structure Entered (x y : Ctrl F P) (n R V d j k : Nat) (w : Books P) : Prop where
  frame : changed x y (slots V (ownerIndex (physical n) k)) (links V (physical n) d)
  val : ∀i,i<slots V (ownerIndex (physical n) k) ∨ slots V (ownerIndex (physical n) k)+2≤i →
    y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result
  stop : y.index 26=links V (physical n) (d+1)
  saved : Saved y (physical n) (slots V (ownerIndex (physical n) k))
    (masks V (physical n) (ownerIndex (physical n) k))
    (PortScanArena.mark n R) (PortRole.bank n R) w j j
  bind : Bind y (slots V (ownerIndex (physical n) k)) (links V (physical n) d)
    (PortRole.bank n R) w j


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem writeRun (sc : Scalars P) (u : Input F P)
    (a : New x u.n R k d v₁ j) (sp : Space R (vault u.n R) T (physical u.n) d)
    (short : d<physical u.n) (pair : 2*k+1<physical u.n)
    (zero : v₁.q j=0)
    (left : (v₁.link j).1<physical u.n) (right : (v₁.link j).2<physical u.n)
    (bits : ∀i<physical u.n,x.index (freshMask u.n R k+i)=(v₁.sets j i).toNat) :
    ∃ y,Runs sc u write x y (writeFee (physical u.n)) ∧
      Entered x y u.n R (vault u.n R) d j k v₁ := by
  obtain ⟨b,q,e,ptr⟩:=locationRun sc u a.count a.base a.axis
  have seen : Seen b 2 v₁ j j :=
    ⟨(e.keep _ (by decide) (by decide) (by decide) (by decide)).trans a.src,
      (e.keep _ (by decide) (by decide) (by decide) (by decide)).trans a.key,
      (e.keep _ (by decide) (by decide) (by decide) (by decide)).trans a.prior,
      (e.keep _ (by decide) (by decide) (by decide) (by decide)).trans a.left,
      (e.keep _ (by decide) (by decide) (by decide) (by decide)).trans a.right⟩
  obtain ⟨v,g,l,h,same⟩:=aimRun sc u seen
    ((e.keep _ (by decide) (by decide) (by decide) (by decide)).trans a.tag)
    ((e.keep _ (by decide) (by decide) (by decide) (by decide)).trans a.role) left right
  obtain ⟨m,p,z⟩:=eraseRun sc u ((same 23 (by decide) (by decide)).trans ptr)
  have keys : Named m 2 (PortScanArena.mark u.n R) (PortRole.bank u.n R) v₁ j j:=
    ⟨h.toSeen.keep (fun _ _ e=>z.ix _ (by omega)),(z.ix _ (by decide)).trans h.vertex,
      (z.ix _ (by decide)).trans h.role₁,(z.ix _ (by decide)).trans h.role₂⟩
  have unchanged (i : Nat) (e' : i<10 ∨ i=25 ∨ i=26 ∨ 49≤i) : m.index i=x.index i :=
    (z.ix _ (by omega)).trans ((same _ (by omega) (by omega)).trans
      (e.keep _ (by omega) (by omega) (by omega) (by omega)))
  have pos := sp.nonzero
  have top := sp.upper
  have mask (i : Nat) (a : i<physical u.n) :
      m.index (freshMask u.n R k+i)=(v₁.sets j i).toNat :=
    (unchanged _ (by unfold freshMask PortSeat.headMasks;omega)).trans (bits _ a)
  obtain ⟨y,d₀,f⟩:=issueRun sc u keys
    ((z.ix _ (by decide)).trans ((same 23 (by decide) (by decide)).trans ptr))
    ((unchanged _ (by decide)).trans a.stop) ((unchanged _ (by decide)).trans a.mask)
    (z.fee.trans zero.symm) mask (by unfold PortScanArena.mark;omega) left
    (by unfold PortScanArena.mark slots;omega)
    (by unfold slots links ownerIndex;omega) (by unfold links freshMask PortSeat.headMasks;omega)
  refine ⟨y,(((q.seq g).seq p).seq d₀).mono (by unfold writeFee locationFee;omega),
    fun i e lo hi=>(f.keep i (by omega) (by omega) (by omega) lo hi).trans (unchanged i (by omega)),
    ?_,f.field.trans (z.field.trans (l.field.trans e.field)),
    f.res.trans (z.res.trans (l.res.trans e.res)),?_,f.saved,f.pin.price,f.pin.left,f.pin.right⟩
  · intro i h
    rw [f.val,z.val _ h,l.val,e.val]
  rw [f.deck];unfold links;omega

#print axioms writeRun

end Rise

end Repair

end Files
end Yard
end Trim
end PortGauge
