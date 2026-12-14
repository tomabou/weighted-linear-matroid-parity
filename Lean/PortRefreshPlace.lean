import PortRefreshMove
/-! Recover the input owner gate and both raw fresh labels through the
real metadata and head of the allocation stack. -/
namespace PortRefresh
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

def preparePrice (t : Table) := PortArm.peek t ;;ₚ PortRoster.prep t
def route := block [.mov 12 10,.mov 13 10] ;;ₚ hop 12 25 2 ;;ₚ hop 13 22 2
def place (t : Table) := preparePrice t ;;ₚ route

theorem locate (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (raw : PortFreshBank.Stored t u x (k::ys)) :
    ∃ y,Runs sc u (preparePrice t) x y (87*physical u.n+54) ∧
      Untouched x y 10 23 ∧ y.index 10=queueBase t u ∧ y.index 22=2*k := by
  obtain ⟨b,c,g,tag,_⟩ := PortArm.peekRun sc sp raw
  have lim := StencilPivotWindow.ceiling t
  have header : StencilPort.header t+1≤archive t u.n := by
    have := PortScanArena.below t u
    omega
  have lay : PortRoster.Layout t u b := by
    refine ⟨(g.same _ (by omega)).trans sp.dim,(g.same _ (by omega)).trans sp.pairs,
      sp.small,?_⟩
    rw [g.same _ (by omega)];exact sp.room
  obtain ⟨z,h,m,f⟩ := PortRoster.prepRun sc lay
  exact ⟨z,(c.seq h).mono (by unfold physical;omega),
    ⟨fun i lo=>(m.same _ (by omega)).trans (g.same _ lo),m.field.trans g.field,
      m.val.trans g.val,m.res.trans g.res⟩,f.left,(m.same _ (by decide)).trans tag⟩

theorem routeRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (base : x.index 10=p) (gate : x.index 25=m) (tip : x.index 22=d) :
    ∃ y,Runs sc u route x y (5*m+5*d+6) ∧ Untouched x y 10 23 ∧
      y.index 12=ptr p m ∧ y.index 13=ptr p d := by
  let b := after sc x [.mov 12 10,.mov 13 10]
  have one := hopRun sc u b 12 25 2 (by decide) (by decide) (by decide)
  have address : b.index 25=m := gate
  rw [address] at one
  let c := jumped b 12 2 m
  have two := hopRun sc u c 13 22 2 (by decide) (by decide) (by decide)
  have label : c.index 22=d := tip
  rw [label] at two
  refine ⟨jumped c 13 2 d,((straight sc u x [.mov 12 10,.mov 13 10]).seq
    (one.seq two)).mono (by change 2+_≤_;omega),⟨?_,rfl,rfl,rfl⟩,?_,?_⟩
  · intro i lo
    simp only [jumped,c,b,after,act]
    repeat rw [set_ne _ _ (by omega)]
  · change x.index 10+m*2=_
    rw [base];unfold ptr;omega
  change x.index 10+d*2=_
  rw [base];unfold ptr;omega

theorem placeRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (raw : PortFreshBank.Stored t u x (k::ys)) (gate : x.index 25=m)
    (small : m<physical u.n) (fresh : 2*k+1<physical u.n) :
    ∃ y,Runs sc u (place t) x y (97*physical u.n+60) ∧ Untouched x y 10 23 ∧
      y.index 12=ptr (queueBase t u) m ∧ y.index 13=ptr (queueBase t u) (2*k) := by
  obtain ⟨b,c,g,base,tip⟩ := locate sc sp raw
  obtain ⟨z,h,m,src,dst⟩ := routeRun sc u b base ((g.same _ (by decide)).trans gate) tip
  exact ⟨z,(c.seq h).mono (by omega),
    ⟨fun i lo=>(m.same _ lo).trans (g.same _ lo),m.field.trans g.field,
      m.val.trans g.val,m.res.trans g.res⟩,src,dst⟩

#print axioms locate
#print axioms routeRun
#print axioms placeRun

end PortRefresh
