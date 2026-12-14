import PortEpochOffsets
/-! The synthetic dummy threshold is *twice the augmented count*
g=count u+u.m, not twice the initial unpadded count. Load the rank
from the actual manifest and perform both extra unary shifts. -/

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

theorem Clean.space (c : Clean x y) (h : Space t u x) : Space t u y := by
  have b:=PortFreshBank.before t u
  refine ⟨⟨(c.same _ (by omega)).trans h.dim,(c.same _ (by omega)).trans h.pairs,
      h.small,?_⟩,(c.same _ (by omega)).trans h.rank,?_,h.even,h.legal⟩
  · rw [c.same _ (by omega)];exact h.room
  · rw [c.same _ (by omega)];exact h.high

def boost (t : TensorBlocks.Table) :=
  PortFreshBank.address t ;;ₚ hop 43 14 1 ;;ₚ hop 44 14 2 ;;ₚ block [.lit 10 0]

theorem boostRun (sc : Scalars P) (h : Space t u x) (cnt : x.index 43=count u)
    (twice : x.index 44=2*count u) :
    ∃ y, Runs sc u (boost t) x y (51*physical u.n+30) ∧ Clean x y ∧
      y.index 10=0 ∧ y.index 43=grand u ∧ y.index 44=2*grand u ∧
      ∀i,21<i→i≠43→i≠44→y.index i=x.index i := by
  obtain ⟨v,r,g,_,_,_,rm⟩:=PortFreshBank.addressRun sc h
  obtain ⟨w,q,e,f,a,k,l⟩:=shift sc u v 43 14 1 (by decide) (by decide) (by decide)
  obtain ⟨z,s,e',f',a',k',l'⟩:=shift sc u w 44 14 2 (by decide) (by decide) (by decide)
  have mc : w.index 14=u.m := (l _ (by decide) (by decide)).trans rm
  have vn : v.index 43=count u :=(g.same _ (by decide)).trans cnt
  have wn : w.index 44=2*count u :=
    (l _ (by decide) (by decide)).trans ((g.same _ (by decide)).trans twice)
  have up : u.m≤physical u.n:=by have := h.legal.2;unfold physical;omega
  let y:=setI z 10 0
  have fixed (i : Nat) (hi : i<10 ∨ 21<i) (ne : i≠43) (nf : i≠44):y.index i=x.index i:=by
    unfold y
    rw [set_ne _ _ (by omega),l' _ nf (by omega),l _ ne (by omega),g.same _ hi]
  refine ⟨y,(r.seq (q.seq (s.seq (straight sc u z [.lit 10 0])))).mono ?_,
    ⟨(e'.trans e).trans g.val,(f'.trans f).trans g.field,(a'.trans a).trans g.res,
      fun _ _=>fixed _ (by omega) (by omega) (by omega)⟩,rfl,?_,?_,fun _ e=>fixed _ (.inr e)⟩
  · change 42*physical u.n+25+(v.index 14*(1+3)+2+(w.index 14*(2+3)+2+1))≤_
    omega
  · unfold y
    rw [set_ne _ _ (by decide),l' _ (by decide) (by decide),k,vn,rm,Nat.mul_one]
    rfl
  · unfold y
    rw [set_ne _ _ (by decide),k',wn,mc,grand];omega

theorem extentBound (sp : Space t u x) (ar : Arena t u R x) :
    0<physical u.n ∧ grand u≤physical u.n ∧
    128≤queueBase t u ∧ queueBase t u+2*physical u.n≤R := by
  have step:=sp.legal
  have d:=ar.above
  have h:=StencilPivotWindow.ceiling t
  unfold PortFreshBank.top PortFreshBank.base extent positions queueBase flags archive at d
  unfold queueBase flags archive physical grand count
  unfold physical at d
  change 0<u.m ∧ u.m≤2*u.g at step
  have equal : u.n=2*u.g:=rfl
  have eqc : count u=u.g+u.m/2:=rfl
  omega

#print axioms boostRun
#print axioms extentBound

end PortEpoch.Physical.Reader

