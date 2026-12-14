import PortRefreshPlace
/-! Write exactly the four lexical price cells of the new normal.
Every old cell and every outside slot is preserved. -/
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

def emit := block [.mov 15 12] ;;ₚ twin true ;;ₚ block [.mov 12 15] ;;ₚ twin false
def installPrices (t : Table) := place t ;;ₚ emit

structure Freshened (x y : Ctrl F P) (m d : Nat) : Prop where
  keep : ∀ i,i<10 ∨ 23<i → y.index i=x.index i
  field : y.field=x.field
  res : y.result=x.result
  vals : ∀ i,i<d ∨ d+4≤i → y.value i=x.value i
  tip : key y d= -key x m
  bud : key y (d+2)=key x m

theorem emitRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (src : x.index 12=m) (dst : x.index 13=d) (apart : m+2≤d ∨ d+4≤m) :
    ∃ y,Runs sc u emit x y 18 ∧ Freshened x y m d := by
  let a := setI x 15 (x.index 12)
  have src' : a.index 12=m := src
  obtain ⟨b,r,g⟩ := twinRun sc u true src' dst (by omega)
  let c := setI b 12 (b.index 15)
  have saved : c.index 12=m := (g.keep 15 (by decide) (by decide)).trans src
  have second : c.index 13=d+2 := g.dst
  obtain ⟨y,s,h⟩ := twinRun sc u false saved second (by omega)
  have same (i : Nat) (lo : i<10 ∨ 23<i) : y.index i=x.index i := by
    rw [h.keep _ (by omega) (by omega)]
    unfold c
    rw [set_ne _ _ (by omega),g.keep _ (by omega) (by omega)]
    exact set_ne _ _ (by omega)
  have tail (i : Nat) (hi : i<d+2 ∨ d+4≤i) : y.value i=b.value i := h.vals _ hi
  have head (i : Nat) (hi : i<d ∨ d+2≤i) : c.value i=x.value i := g.vals _ hi
  refine ⟨y,(straight sc u x [.mov 15 12]).seq (r.seq ((straight sc u b [.mov 12 15]).seq s)),
    same,h.field.trans g.field,h.res.trans g.res,
    fun i hi=>(h.vals i (by omega)).trans (head i (by omega)),?_,?_⟩
  · unfold key
    rw [tail _ (by omega),tail _ (by omega)]
    exact g.copy
  rw [h.copy]
  change key c m=_
  unfold key
  rw [head _ (by omega),head _ (by omega)]

theorem installRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (raw : PortFreshBank.Stored t u x (k::ys)) (gate : x.index 25=m)
    (small : m<physical u.n) (fresh : 2*k+1<physical u.n) (a : m≠2*k) (b : m≠2*k+1) :
    ∃ y,Runs sc u (installPrices t) x y (97*physical u.n+78) ∧
      Freshened x y (ptr (queueBase t u) m) (ptr (queueBase t u) (2*k)) := by
  obtain ⟨z,r,e,src,dst⟩ := placeRun sc sp raw gate small fresh
  obtain ⟨y,s,h⟩ := emitRun sc u z src dst (by unfold ptr;omega)
  exact ⟨y,(r.seq s).mono (by omega),fun i l=>(h.keep i l).trans (e.same i l),
    h.field.trans e.field,h.res.trans e.res,fun _ l=>(h.vals _ l).trans (congrFun e.val _),
    h.tip.trans (by rw [key,e.val];rfl),h.bud.trans (by rw [key,e.val];rfl)⟩

#print axioms emitRun
#print axioms installRun

end PortRefresh
