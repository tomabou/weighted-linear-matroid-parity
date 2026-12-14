import PortEpochBoost
/-! Register staging with no price, matrix, or high-word modification. -/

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

structure Live (t : TensorBlocks.Table) (u : Input F P) (R V d : Nat) (x : Ctrl F P) : Prop where
  zero : x.index 10=0
  count0 : x.index 22=0
  first : x.index 23=queueBase t u
  cards : x.index 35=V+8*physical u.n
  dim : x.index 40=physical u.n
  price : x.index 41=queueBase t u
  marks : x.index 42=mark u.n R
  cnt : x.index 43=grand u
  twice : x.index 44=2*grand u
  endAt : x.index 46=V+8*physical u.n+4*d
  mask : x.index 47=queueBase t u+physical u.n
  finish : x.index 48=queueBase t u+physical u.n+physical u.n

def locate (t : TensorBlocks.Table) :=
  ((origin t ;;ₚ widen) ;;ₚ (route ;;ₚ query)) ;;ₚ boost t

theorem locateRun (sc : Scalars P) (sp : Space t u x) (ar : Arena t u R x)
    (dim : x.index 1=physical u.n) (reg : Registry x (physical u.n) R V n) :
    ∃ y,Runs sc u (locate t) x y (800*physical u.n+120) ∧ Clean x y ∧ Live t u R V n y := by
  obtain ⟨v,r,e,p,g,b⟩:=originRun sc sp ar
  obtain ⟨w,s,i,o⟩:=widenRun sc p g b ((e.same _ (by decide)).trans dim)
  have f:=e.trans i
  obtain ⟨d,l,j,h⟩:=routeRun sc o ((f.same _ (by decide)).trans dim)
  have a:=f.trans j
  obtain ⟨_,_,lo,z⟩:=extentBound sp ar
  have high : 128≤R:=by omega
  have c : Registry d (physical u.n) R V n:=by
    have he : 128≤rootCell R (physical u.n):=by unfold rootCell;omega
    exact ⟨(a.same _ (by omega)).trans reg.base,(a.same _ (by omega)).trans reg.endAt⟩
  obtain ⟨q,m,k,ptr,stop,keep⟩:=queryRun sc u high c h.file ((a.same _ (by decide)).trans dim)
  have prior:=a.trans k
  obtain ⟨y,t,pres,zero,C,D,safe⟩:=boostRun sc (Clean.space prior sp)
    ((keep _ (by decide) (by decide) (by decide) (by decide)).trans h.cnt)
    ((keep _ (by decide) (by decide) (by decide) (by decide)).trans h.twice)
  have fix (j : Nat) (w : j=22∨j=23∨j=40∨j=41∨j=42∨j=47∨j=48) : y.index j=d.index j :=
    (safe j (by omega) (by omega) (by omega)).trans (keep j (by omega) (by omega) (by omega) (by omega))
  have lim : count u≤physical u.n:=sp.small
  refine ⟨_,(((r.seq s).seq (l.seq m)).seq t).mono (by omega), prior.trans pres,zero,
    (fix _ (by decide)).trans h.count0,(fix _ (by decide)).trans h.first,
    (safe _ (by decide) (by decide) (by decide)).trans ptr,(fix _ (by decide)).trans h.dim,
    (fix _ (by decide)).trans h.price,(fix _ (by decide)).trans h.marks,C,D,
    (safe _ (by decide) (by decide) (by decide)).trans stop,(fix _ (by decide)).trans h.mask,
    (fix _ (by decide)).trans h.finish⟩

#print axioms locateRun

end PortEpoch.Physical.Reader

