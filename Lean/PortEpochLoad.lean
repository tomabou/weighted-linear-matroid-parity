import PortEpochMerge
import PortScrubSeed
import PortChartGaugeFileLifetime
/-! Initialization relies only on actual chart widths and arena header.
Even the two pointer offsets 256N, 298N are realized by increment loops. -/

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

abbrev Clean (x y : Ctrl F P) := Quiet x y 10 49

theorem converted (e : Untouched x y 10 36) : Clean x y :=
  ⟨e.val,e.field,e.res,fun _ h=>e.same _ (by omega)⟩

theorem unchanged (e : Step x y i j k) (v : 10≤i ∧ i≤48) : Clean x y :=
  ⟨e.val,e.field,e.res,fun _ h=>e.fix _ (by omega) (by omega)⟩

def origin (t : TensorBlocks.Table) :=
  PortRole.recover t ;;ₚ PortRoster.entry t ;;ₚ hop 10 13 1

theorem originRun (sc : Scalars P) (sp : Space t u x) (ar : Arena t u R x) :
    ∃ y, Runs sc u (origin t) x y (160*physical u.n+60) ∧ Clean x y ∧
    y.index 10=queueBase t u ∧ y.index 13=count u ∧ y.index 36=R := by
  obtain ⟨v,r,e,b,_⟩:=PortRole.recoverRun sc sp
  have f:=converted e
  have a:=PortFreshBank.before t u
  have lay : PortRoster.Layout t u v:=by
    refine ⟨(f.same _ (by omega)).trans sp.dim,(f.same _ (by omega)).trans sp.pairs,
      sp.small,?_⟩
    rw [f.same _ (by omega)];exact sp.room
  obtain ⟨w,t₁,q,start,_,g⟩:=PortRoster.entryRun sc lay
  let y:=PortChart.Replay.jumped w 10 1 (w.index 13)
  have t₂:=PortChart.Replay.hopRun sc u w 10 13 1 (by decide) (by decide) (by decide)
  have keep (i : Nat) (a : i≠10) (b : i≠11) : y.index i=w.index i:=by
    unfold y PortChart.Replay.jumped;rw [set_ne _ _ b,set_ne _ _ a]
  have k : y.index 10=w.index 10+w.index 13*1:=rfl
  have small:=sp.small
  have stable : Clean v w:=⟨q.val,q.field,q.res,fun _ h=>q.same _ (by omega)⟩
  refine ⟨_,(r.seq (t₁.seq t₂)).mono ?_,(f.trans stable).trans ⟨rfl,rfl,rfl,fun _ _=>keep _ (by omega) (by omega)⟩,
    ?_,(keep _ (by decide) (by decide)).trans g,?_⟩
  · rw [g];unfold PortScanMeta.fee physical;omega
  · rw [k,start,g,Nat.mul_one];rfl
  rw [keep _ (by decide) (by decide),q.same _ (by decide),b,ar.first]

def cache : List Atom := [.mov 41 10,.mov 43 13,.lit 44 0,.mov 40 1,.mov 23 10,.lit 22 0,.lit 10 0]
def widen := block cache ;;ₚ hop 44 43 2

structure Init (t : TensorBlocks.Table) (u : Input F P) (R : Nat) (x : Ctrl F P) : Prop where
  zero : x.index 10=0
  count0 : x.index 22=0
  first : x.index 23=queueBase t u
  arena : x.index 36=R
  dim : x.index 40=physical u.n
  price : x.index 41=queueBase t u
  cnt : x.index 43=count u
  twice : x.index 44=2*count u

theorem widenRun (sc : Scalars P) (origin : x.index 10=queueBase t u)
    (g : x.index 13=count u) (ptr : x.index 36=R) (size : x.index 1=physical u.n) :
    ∃ y, Runs sc u widen x y (5*count u+9) ∧ Clean x y ∧ Init t u R y := by
  let v:=after sc x cache
  have f : Clean x v:=by
    refine ⟨rfl,rfl,rfl,?_⟩
    intro i e
    simp only [v,after,cache,act]
    repeat rw [set_ne _ _ (by omega)]
  have n : v.index 43=count u:=g
  obtain ⟨y,r,l,p,b,k,h⟩:=shift sc u v 44 43 2 (by decide) (by decide) (by decide)
  refine ⟨_,((straight sc u x cache).seq r).mono ?_,
    f.trans ⟨l,p,b,fun _ _=>h _ (by omega) (by omega)⟩,
    h _ (by decide) (by decide),h _ (by decide) (by decide),
    (h _ (by decide) (by decide)).trans origin,(h _ (by decide) (by decide)).trans ptr,
    (h _ (by decide) (by decide)).trans size,(h _ (by decide) (by decide)).trans origin,
    (h _ (by decide) (by decide)).trans g,?_⟩
  · change 7+(v.index 43*(2+3)+2)≤_;omega
  rw [k,n,show v.index 44=0 from rfl];omega

#print axioms originRun
#print axioms widenRun

end PortEpoch.Physical.Reader

