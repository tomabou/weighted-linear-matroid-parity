import PortEpochDoorChild
/-! Intersect real cells once when the exposure predicate succeeds,
and set the two exposed bits only after that intersection. -/

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)
open PortFreshBank (top)
open PortArm.Donor (Tagged)
open PortSeat (Locator Hooks)

open PortGauge.Trim.Yard.Files (zeroCell Saved)
open PortOwnerView (View)
open ForestLine.Executable (Frontline Book)
open PortChart.Exit (RoundInvariant)
namespace Bit
variable {old : Frontline F P} {d : Desk F P} {ds : Nat→Option Nat} {δ : Lex P}
open PortOwnerView (Floor layer atlas)
open PortChart.Exit.Reopen (Shell)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
variable {C Z : Nat}


def pair := one 12 ;;ₚ one 13
def paint := mount ;;ₚ detect ;;ₚ fork (.le 19 10) skip pair

structure Limits (w : Books P) (j n N : Nat) : Prop where
  left : n≤(w.link j).1
  right : n≤(w.link j).2
  low : (w.link j).1 < N
  high : (w.link j).2 < N

theorem pairRun (sc : Scalars P) (u : Input F P)
    (o : Limits w j n N) (lo : 128≤p) (b : x.index 47=p)
    (l : x.index 12=(w.link j).1) (r : x.index 13=(w.link j).2) :
    ∃ y,Runs sc u pair x y (8*N+10) ∧ Effect x y p n N ∧
      ∀ i,i<N→(y.index (p+i)≠0↔x.index (p+i)≠0 ∨ endpoint w j i) := by
  obtain ⟨a,s,z,c,f⟩:=oneRun sc u 12 (by decide) (by decide) lo b l o.left o.low
  obtain ⟨y,t,d,_,g⟩:=oneRun sc u 13 (by decide) (by decide) lo
    ((z.base lo 47 (by decide) (by decide)).trans b)
    ((c _ (by decide) (by decide)).trans r) o.right o.high
  refine ⟨_,(s.seq t).mono (by omega),z.trans d,?_⟩
  intro i h
  rw [g i h,f i h,_root_.or_assoc,endpoint]

theorem paintRun (sc : Scalars P) (u : Input F P) (d : Bitmap x n p L)
    (o : Limits w j n N) (c : Card x n p w j (x.index 35)) :
    ∃ y,Runs sc u paint x y (19*N+23) ∧ Effect x y p n N ∧
      ∀ i,i<N→(y.index (p+i)≠0↔x.index (p+i)≠0 ∨
        L.any (w.sets j)=true ∧ endpoint w j i) := by
  obtain ⟨v,r,q,i,h,z,l,b,t⟩:=mountChild sc u d c
  have low:=d.low
  have sz:=o.low;have small:=o.left
  obtain ⟨a,s,f,g⟩:=detectRun (n:=n) sc u ((q.same 10 (by decide)).trans d.zero) (by omega)
    b (by rw [q.same _ (by decide),d.endAt,l])
  rw [z,t] at g
  have e:Quiet x a 11 35:=⟨f.vals.trans q.vals,f.field.trans q.field,f.res.trans q.res,
    fun i h=>(f.same _ (by omega)).trans (q.same _ (by omega))⟩
  have zero : a.index 10=0:=(e.same 10 (by decide)).trans d.zero
  by_cases hit : L.any (w.sets j)=true
  · have miss : ¬test a (.le 19 10):=by
      rw [test,zero];have :=g.mpr (.inr hit);omega
    obtain ⟨y,v,m,jy⟩:=pairRun sc u o low ((e.same 47 (by decide)).trans d.base)
      ((f.same 12 (by decide)).trans i) ((f.same 13 (by decide)).trans h)
    refine ⟨_,(r.seq (s.seq (Runs.no miss v _))).mono (by omega),(held e).trans m,?_⟩
    intro k mk
    rw [jy k mk,e.same _ (by omega),and_iff_right hit]
  have yes : test a (.le 19 10):=by rw [test,zero];grind only
  refine ⟨_,(r.seq (s.seq (Runs.yes yes (Runs.skip _ _ _) _))).mono (by omega),held e,?_⟩
  intro k _
  rw [e.same (p+k) (by omega),or_iff_left (fun e=>hit e.1)]

#print axioms paintRun
end Bit
end PortEpoch.Physical.Reader
