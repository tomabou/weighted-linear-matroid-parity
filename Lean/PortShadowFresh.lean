import PortRefreshFold
import PortShadowTick
/-! Access the shadow bank without overwriting the pending fork or
the allocator. Low controls 24–28 remain valid throughout this phase. -/
namespace PortShadow
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open PortChart.Exit.Sweeper (Cue Plays stage deck card order lane Within)
open PortChart.Exit.Sweeper.Driver (words tag program price)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {a b e : Cue} {cs ds es ls rs ps qs : List Cue} {D : Nat→Nat}
  {N T M B A n R i j k l p q : Nat} {f : Frontline F P}
open PortArm (owner slot pointer Directory)
open PortArm.Donor (Tagged)
open PortRoster (Roster Encoded Shows Slot)
open PortRoster.Stem (encode)
open PortChart.Exit (Station Books)
open PortScanArena (mark Arena)
open PortChart.Exit.Sweeper (scheduling stageEq deckSize axisCol)
open PortChart.Replay (hop jumped hopRun Untouched)
variable {r : Roster} {h₀ : Books P} {L : Nat}
open PortScrub (atRun atStep)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
variable {m d : Nat} {ys : List Nat}
open PortRefresh (Freshened emit emitRun)

def markPrice (t : Table) := ((PortArm.peek t ;;ₚ PortScanMeta.locate t)
  ;;ₚ block [.get 23 10]) ;;ₚ hop 23 1 282

theorem markPriceRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (ar : Arena t u R x) (raw : PortFreshBank.Stored t u x (k::ys))
    (size : x.index 1=physical u.n) :
    ∃y,Runs sc u (markPrice t) x y (447*physical u.n+68) ∧ Untouched x y 10 23 ∧
      y.index 22=2*k ∧ y.index 23=base u.n R := by
  obtain ⟨b,c,g,tip,_⟩ := PortArm.peekRun sc sp raw
  have space := (PortFreshBank.Frame.scratch t u (by decide) (by decide) g).space sp
  obtain ⟨z,e,f,cur⟩ := PortScanMeta.locateRun sc space
  let v := setI z 23 (z.index (z.index 10))
  have root : v.index 23=R := by
    change z.index (z.index 10)=_
    have := PortFreshBank.before t u
    rw [cur,f.same _ (by unfold PortFreshBank.top;omega),g.same _ (by unfold PortFreshBank.top;omega),ar.first]
  have n : v.index 1=physical u.n := (f.same 1 (by decide)).trans ((g.same 1 (by decide)).trans size)
  have q := hopRun sc u v 23 1 282 (by decide) (by decide) (by decide)
  rw [n] at q
  refine ⟨jumped v 23 282 (physical u.n),(((c.seq e).seq
      (straight sc u z [.get 23 10])).seq q).mono (by simp only [PortScanMeta.fee,List.length_cons,List.length_nil];omega),
    ⟨?_,f.field.trans g.field,f.val.trans g.val,f.res.trans g.res⟩,?_,?_⟩
  · intro i lo
    unfold jumped v
    repeat rw [set_ne _ _ (by omega)]
    rw [f.same _ (by omega),g.same _ lo]
  · exact (f.same 22 (by decide)).trans tip
  change v.index 23+physical u.n*282=_
  rw [root,base,Nat.mul_comm]

def prefresh (t : Table) := markPrice t ;;ₚ PortRoster.prep t
def route := block [.mov 12 10,.mov 13 23] ;;ₚ hop 12 25 2 ;;ₚ hop 13 22 2

theorem prefreshRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (ar : Arena t u R x) (raw : PortFreshBank.Stored t u x (k::ys))
    (size : x.index 1=physical u.n) :
    ∃y,Runs sc u (prefresh t) x y (492*physical u.n+93) ∧ Untouched x y 10 23 ∧
      y.index 10=queueBase t u ∧ y.index 22=2*k ∧ y.index 23=base u.n R := by
  obtain ⟨b,c,g,tip,root⟩ := markPriceRun sc sp ar raw size
  have space := (PortFreshBank.Frame.scratch t u (by decide) (by decide) g).space sp
  obtain ⟨z,h,m,f⟩ := PortRoster.prepRun sc space.toLayout
  exact ⟨z,(c.seq h).mono (by unfold physical;omega),
    ⟨fun i lo=>(m.same _ (by omega)).trans (g.same _ lo),m.field.trans g.field,
      m.val.trans g.val,m.res.trans g.res⟩,f.left,(m.same _ (by decide)).trans tip,
      (m.same _ (by decide)).trans root⟩

#print axioms markPriceRun
#print axioms prefreshRun

end PortShadow
