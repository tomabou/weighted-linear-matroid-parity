import PortChartGaugeYardLoad

/-! Recover the rank and marker count, respectively from the real archive and the pair-count descriptor. Preserve the old walk length in register 22. -/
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

open PortFreshBank (Space)
theorem Same.space (f : Same x y) (a : Space t u x) : Space t u y := by
  have o := PortFreshBank.before t u
  have e : y.index (header t+1)=x.index (header t+1) := f.keep _ (.inr (.inr (by omega)))
  exact ⟨⟨(f.keep _ (.inr (.inr o.1))).trans a.dim,
    (f.keep _ (.inr (.inr (by omega)))).trans a.pairs,a.small,by rw [e];exact a.room⟩,
    (f.keep _ (.inr (.inr (by omega)))).trans a.rank,
    by rw [e];exact a.high,a.even,a.legal⟩

structure Fixed (t : Table) (u : Input F P) (R : Nat) (x : Ctrl F P) : Prop extends
    Header x (roof u.n R) (physical u.n) where
  queue : x.index 28=queueBase t u
  scratch : x.index 29=queueBase t u+physical u.n
  rank : x.index 31=u.m
  pairs : x.index 32=count u
  target : x.index 35=control t u.n
  dim : x.index 1=physical u.n

def rankCmd (t : Table) := PortFreshBank.address t ;;ₚ block [.mov 31 14,.mov 32 13]
def banksCmd (t : Table) := PortRoster.prep t ;;ₚ block [.mov 28 10,.mov 29 14]
def calculate (t : Table) := ((begin t ;;ₚ rankCmd t) ;;ₚ banksCmd t) ;;ₚ Reroll.seek t
def baseCost (n : Nat) := price n+153*physical n+66


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem calculateRun (sc : Scalars P) (sp : Space t u x)
    (a : Arena t u R x) (dim : x.index 1=physical u.n) (inner : x.index 5=width u.n) :
    ∃y,Runs sc u (calculate t) x y (baseCost u.n) ∧ Same x y ∧ Fixed t u R y := by
  obtain ⟨b,po,keep,word⟩ := beginRun sc sp a dim inner
  obtain ⟨v,p₁,f,_,_,counted,rank⟩ := PortFreshBank.addressRun sc (keep.space sp)
  let c := setI (setI v 31 (v.index 14)) 32 (v.index 13)
  have middle (i : Nat) (h : guard i ∨ 24≤i ∧ i≤27) : c.index i=b.index i := by
    unfold guard at h
    unfold c
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),f.same _ (by omega)]
  have same : Same b c := ⟨fun i h=>middle i (.inl h),f.field,f.val,f.res⟩
  have p₂ : Runs sc u (block [.mov 31 14,.mov 32 13]) v c 2 := straight sc u v _
  obtain ⟨z,p₃,g,two⟩ := PortRoster.prepRun sc ((keep.trans same).space sp).toLayout
  let m := setI (setI z 28 (z.index 10)) 29 (z.index 14)
  have p₄ : Runs sc u (block [.mov 28 10,.mov 29 14]) z m 2 := straight sc u z _
  have later (i : Nat) (h : guard i ∨ 24≤i ∧ i≤27 ∨ i=31 ∨ i=32) :
      m.index i=c.index i := by
    unfold guard at h
    unfold m
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),g.same _ (by omega)]
  have stable : Same x m := (keep.trans same).trans
    ⟨fun i h=>later i (.inl h),g.field,g.val,g.res⟩
  obtain ⟨y,p₅,d,target,all⟩ := Reroll.seekRun sc t u
    ((stable.keep _ (.inl (by decide))).trans dim)
  have last : Same m y := ⟨fun i h=>all _ (by unfold guard at h;omega)
    (by unfold guard at h;omega),d.field,d.val,d.res⟩
  have fixed (i : Nat) (l : 24≤i) (h : i≤27) : y.index i=b.index i :=
    (all i (by omega) (by omega)).trans ((later _ (by omega)).trans (middle _ (by omega)))
  refine ⟨y,(((po.seq (p₁.seq p₂)).seq (p₃.seq p₄)).seq p₅).mono ?_,stable.trans last,
    ⟨⟨(fixed _ (by decide) (by decide)).trans word.first,
      (fixed _ (by decide) (by decide)).trans word.bills,
      (fixed _ (by decide) (by decide)).trans word.axes,
      (fixed _ (by decide) (by decide)).trans word.masks⟩,?_,?_,?_,?_,target,
      ((stable.trans last).keep _ (.inl (by decide))).trans dim⟩⟩
  · unfold baseCost Reroll.seekFee physical;omega
  · rw [all _ (by decide) (by decide)]
    unfold m
    rw [set_ne _ _ (by decide),set_eq,two.left,Nat.add_zero]
  · rw [all _ (by decide) (by decide)]
    unfold m
    rw [set_eq,two.right,Nat.add_zero];rfl
  · rw [all _ (by decide) (by decide),later _ (by omega)]
    unfold c
    rw [set_ne _ _ (by decide),set_eq,rank]
  rw [all _ (by decide) (by decide),later _ (by omega)]
  unfold c
  rw [set_eq,counted]

#print axioms calculateRun

end Yard
end Trim
end PortGauge
