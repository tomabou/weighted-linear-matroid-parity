import PortRefreshPC
/-! Rebase the old half-width endpoint prices to the full-N workspace.
The copy is ascending; each source cell is always disjoint from the
entire output slice. -/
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

def copyBurst := block (move false) ;;ₚ block [.inc 15]
def carry (t : Table) := PortRoster.prep t ;;ₚ block [.mov 12 14,.mov 13 10] ;;ₚ loop (.le 1 15) copyBurst

structure During (N p k : Nat) (x y : Ctrl F P) : Prop where
  src : y.index 12=p+N+k
  dst : y.index 13=p+k
  next : y.index 15=k
  fix : ∀ i,i<10 ∨ 21<i →y.index i=x.index i
  field : y.field=x.field
  res : y.result=x.result
  vals : ∀ i,i<p ∨ p+k≤i → y.value i=x.value i
  low : ∀ i,i<k → y.value (p+i)=x.value (p+N+i)

theorem copyRun (sc : Scalars P) (u : Input F P) (h : During N p k x y) (a : k<N) :
    ∃ z,Runs sc u copyBurst y z 5 ∧ During N p (k+1) x z := by
  have d := h.dst
  have s := h.src
  obtain ⟨b,r,g⟩ := moveRun sc u false y (by omega)
  have eq := g.copy
  rw [d,s,h.vals _ (by omega)] at eq
  refine ⟨_,r.seq (straight sc u b [.inc 15]),
    ?_,?_,?_,fun i m=>(set_ne _ _ (by omega)).trans ((g.keep _ (by omega) (by omega)).trans (h.fix i m)),
    g.field.trans h.field,g.res.trans h.res,?_,?_⟩
  · change b.index 12=_
    rw [g.src,s];omega
  · change b.index 13=_
    rw [g.dst,d];omega
  · change b.index 15+1=_
    rw [g.keep _ (by decide) (by decide),h.next]
  · intro i hi
    exact (g.vals _ (by omega)).trans (h.vals _ (by omega))
  intro i m
  rcases Nat.lt_or_eq_of_le (show i≤k by omega) with lt|rfl
  · exact (g.vals _ (by omega)).trans (h.low i lt)
  exact eq

theorem carryRun (sc : Scalars P) (h : PortRoster.Layout t u x) (dim : x.index 1=physical u.n) :
    ∃ y,Runs sc u (carry t) x y (52*physical u.n+28) ∧
      During (physical u.n) (queueBase t u) (physical u.n) x y := by
  obtain ⟨b,r,m,g⟩ := PortRoster.prepRun sc h
  let z := after sc b [.mov 12 14,.mov 13 10]
  have start : During (physical u.n) (queueBase t u) 0 x z := by
    refine ⟨g.right,g.left,g.cursor,?_,m.field,m.res,fun _ _=>congrFun m.val _,fun _ l=>by omega⟩
    intro i e
    simp only [z,after,act]
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),m.same _ e]
  obtain ⟨y,c,d⟩ := iterate (sc:=sc) (u:=u) (n:=physical u.n) (d:=.le 1 15)
    (body:=copyBurst) (k:=5) (fun i y=>During (physical u.n) (queueBase t u) i x y) start
    (fun _ l _ h=>⟨by rw [test,h.fix _ (by decide),dim,h.next];omega,copyRun sc u h l⟩)
    (fun _ h=>by rw [test,h.fix _ (by decide),dim,h.next];omega)
  exact ⟨y,(r.seq ((straight sc u b [.mov 12 14,.mov 13 10]).seq c)).mono
    (by change 45*(64*u.n)+25+(2+_)≤_;unfold physical;omega),d⟩

#print axioms copyRun
#print axioms carryRun

end PortRefresh
