import PortShadowFresh
/-! Recover both addresses in the same layout used throughout the
phase, then write only the two genuinely new prices. -/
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
theorem routeRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (base : x.index 10=p) (dst : x.index 23=q) (gate : x.index 25=m) (tip : x.index 22=d) :
    ∃ y,Runs sc u route x y (5*m+5*d+6) ∧ Untouched x y 10 23 ∧
      y.index 12=ptr p m ∧ y.index 13=ptr q d := by
  let b := after sc x [.mov 12 10,.mov 13 23]
  have one := hopRun sc u b 12 25 2 (by decide) (by decide) (by decide)
  have address : b.index 25=m := gate
  rw [address] at one
  let c := jumped b 12 2 m
  have two := hopRun sc u c 13 22 2 (by decide) (by decide) (by decide)
  have label : c.index 22=d := tip
  rw [label] at two
  refine ⟨jumped c 13 2 d,((straight sc u x [.mov 12 10,.mov 13 23]).seq
    (one.seq two)).mono (by change 2+_≤_;omega),⟨?_,rfl,rfl,rfl⟩,?_,?_⟩
  · intro i lo
    simp only [jumped,c,b,after,act]
    repeat rw [set_ne _ _ (by omega)]
  · change x.index 10+m*2=_
    rw [base];unfold ptr;omega
  change x.index 23+d*2=_
  rw [dst];unfold ptr;omega


def plant (t : Table) := prefresh t ;;ₚ route ;;ₚ emit

theorem plantRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (ar : Arena t u R x) (raw : PortFreshBank.Stored t u x (k::ys))
    (size : x.index 1=physical u.n) (gate : x.index 25=m)
    (small : m<physical u.n) (fresh : 2*k+1<physical u.n) (wide : 128≤header t) :
    ∃ y,Runs sc u (plant t) x y (502*physical u.n+117) ∧
      Freshened x y (ptr (queueBase t u) m) (ptr (base u.n R) (2*k)) := by
  obtain ⟨b,c,g,p,tip,a₀⟩ := prefreshRun sc sp ar raw size
  obtain ⟨z,h,e,src,dst⟩ := routeRun sc u b p a₀ ((g.same _ (by decide)).trans gate) tip
  have high := PortRole.space ar wide
  have := PortScanArena.order t u
  obtain ⟨y,s,out⟩ := emitRun sc u z src dst (by unfold ptr base;omega)
  have v := e.val.trans g.val
  exact ⟨y,(c.seq (h.seq s)).mono (by omega),fun i l=>(out.keep i l).trans ((e.same i l).trans (g.same i l)),
    out.field.trans (e.field.trans g.field),out.res.trans (e.res.trans g.res),
    fun _ l=>(out.vals _ l).trans (congrFun v _),
    out.tip.trans (by rw [key,v];rfl),out.bud.trans (by rw [key,v];rfl)⟩

#print axioms routeRun
#print axioms plantRun

end PortShadow
