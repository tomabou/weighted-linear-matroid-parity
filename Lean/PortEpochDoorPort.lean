import PortEpochDoorAtom
/-! O(N) once to clear the decision register and select the physical
disclosure row. Never follow a chain of logical key aliases. -/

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


def zoom := atStep 26 42 42 ;;ₚ block [.inc 26,.inc 26,.get 26 26] ;;ₚ
  hop 26 13 1 ;;ₚ block [.get 26 26]

theorem zoomRun (sc : Scalars P) (u : Input F P)
    (sz : x.index 1=physical u.n) (inputs : x.index 42=mark u.n R)
    (a : x.index 13=i) (hi : i<physical u.n) (low : 128≤R) (far : R≤V)
    (base : x.index (PortOwnerView.index R (physical u.n))=atlas V (physical u.n))
    (row : x.index (atlas V (physical u.n)+i)=layer V (physical u.n) i) :
    ∃y,Runs sc u zoom x y (49*physical u.n+9) ∧ Quiet x y 11 27 ∧
      y.index 26=layer V (physical u.n) i := by
  obtain ⟨z,r,e⟩:=atRun sc u x 26 42 42 (by decide) (by decide)
  have q : Quiet x z 11 27:=⟨e.val,e.field,e.res,fun _ _=>e.fix _ (by omega) (by omega)⟩
  let p:=PortOwnerView.index R (physical u.n)
  have pl : 128≤p:=by unfold p PortOwnerView.index;omega
  have eq : z.index 26+2=p:=by rw [e.sum,sz,inputs,mark];unfold p PortOwnerView.index;omega
  let v:=after sc z [.inc 26,.inc 26,.get 26 26]
  have z₀ : Quiet z v 26 27:=qblock sc z _ (by decide)
  have addr : v.index 26=atlas V (physical u.n):=by
    change (setI (setI z 26 (z.index 26+1)) 26 (z.index 26+2)).index (z.index 26+2)=_
    rw [eq,set_ne _ _ (by omega),set_ne _ _ (by omega),q.same _ (by omega)]
    exact base
  have xv : Quiet x v 11 27:=q.trans
    ⟨z₀.vals,z₀.field,z₀.res,fun _ _=>z₀.same _ (by omega)⟩
  have m : v.index 13=i:=(z₀.same _ (by decide)).trans ((e.fix _ (by decide) (by decide)).trans a)
  obtain ⟨b,s,u₁,u₂,u₃,b₀,fix⟩:=shift sc u v 26 13 1 (by decide) (by decide) (by decide)
  have xb:= xv.trans (show Quiet v b 11 27 from
    ⟨u₁,u₂,u₃,fun _ _=>fix _ (by omega) (by omega)⟩)
  have bz : b.index 26=atlas V (physical u.n)+i:=by rw [b₀,addr,m,Nat.mul_one]
  have pos : 128≤atlas V (physical u.n):=by unfold atlas;omega
  rw [sz] at r
  rw [m] at s
  refine ⟨_,(r.seq ((straight sc u z [.inc 26,.inc 26,.get 26 26]).seq
    (s.seq (straight sc u b [.get 26 26])))).mono ?_,xb.trans (qblock sc b _ (by decide)),?_⟩
  · simp only [List.length_cons,List.length_nil];omega
  change b.index (b.index 26)=_
  rw [bz,xb.same _ (by omega),row]

def prep := block [.lit 10 0,.mov 23 41,.mov 47 41,.mov 48 41] ;;ₚ hop 48 44 1

theorem prepRun (sc:Scalars P) (u:Input F P)
    (tgt:x.index 41=p) (size:x.index 44=n) :
    ∃ y,Runs sc u prep x y (4*n+6) ∧ y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (∀j,j≠10→j≠11→j≠23→j≠47→j≠48→y.index j=x.index j) ∧
      y.index 10=0 ∧ y.index 23=p ∧ y.index 47=p ∧ y.index 48=p+n := by
  let v:=after sc x [.lit 10 0,.mov 23 41,.mov 47 41,.mov 48 41]
  obtain ⟨b,r,s,e,g,m,fix⟩:=shift sc u v 48 44 1 (by decide) (by decide) (by decide)
  have len : v.index 44=n:=size
  rw [len] at r
  refine ⟨_,((straight sc u x [.lit 10 0,.mov 23 41,.mov 47 41,.mov 48 41]).seq r).mono ?_,
    s,e,g,?_,(fix 10 (by decide) (by decide)).trans rfl,
    (fix 23 (by decide) (by decide)).trans tgt,(fix 47 (by decide) (by decide)).trans tgt,?_⟩
  · simp only [List.length_cons,List.length_nil];omega
  · intro j l f h a c
    rw [fix _ c f]
    simp only [v,after,act]
    rw [set_ne _ _ c,set_ne _ _ a,set_ne _ _ h,set_ne _ _ l]
  rw [m,len,Nat.mul_one];exact congrArg (·+n) tgt

#print axioms zoomRun
#print axioms prepRun
end Bit
end PortEpoch.Physical.Reader
