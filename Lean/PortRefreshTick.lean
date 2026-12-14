import PortRefreshPreTick

/-! The clock starts from a monetary increment in the signed cap ABI
(value registers 10,11). It updates every live record on a full-width
panel, even when unused slots carry entirely arbitrary role words. -/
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
open ParityPrice (Lex)
open PortRole (Words bank)
variable {a₀ : Desk F P} {δ : Lex P}

def tick (t : Table) := preTick t ;;ₚ PortClockShift.sweep

structure ClockFrame (t : Table) (u : Input F P) (x y : Ctrl F P) : Prop where
  fix : ∀ i,i<10∨36<i→y.index i=x.index i
  field : y.field=x.field
  res : y.result=x.result
  vals : ∀ i,i<12∨14≤i→i<queueBase t u ∨ queueBase t u+2*physical u.n≤i→y.value i=x.value i

theorem tickRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (ar : Arena t u R x) (size : x.index 1=physical u.n)
    (wide : 128≤header t) (bound : ∀ i∈a₀.shelf.axes,i<physical u.n)
    (words : Words u.n R x a₀) (prices : Prices t u x a₀) (pay : key x 10=δ) :
    ∃ y,Runs sc u (tick t) x y (463*physical u.n+83) ∧ ClockFrame t u x y ∧
      Words u.n R y (a₀.bump δ) ∧ Prices t u y (a₀.bump δ) := by
  have high := PortRole.space ar wide
  have := PortScanArena.order t u
  have := PortScanArena.below t u
  have lo : 128≤queueBase t u := by omega
  have bankLow : 128≤bank u.n R := by unfold bank;omega
  obtain ⟨z,c,h⟩ := preTickRun sc sp ar size
  let roles := fun i=>Raw.decode (z.index (bank u.n R+i))
  obtain ⟨y,k,m⟩ := Raw.sweepRun sc u roles h.left h.roles h.size
    (by omega) (by omega) (fun _ _=>rfl)
  have exactRole (i) (v : i∈a₀.shelf.axes) : roles i=a₀.s.g.role i := by
    unfold roles
    rw [h.fix _ (by omega),words _ v,Raw.decodeCode]
  refine ⟨y,(c.seq k).mono (by omega),
    ⟨fun i hi=>(m.keep i (by omega)).trans (h.fix i hi),m.field.trans h.field,
      m.res.trans h.res,fun i a b=>(m.val i b).trans (h.vals i a)⟩,?_,?_⟩
  · intro i v
    exact (m.keep _ (by omega)).trans ((h.fix _ (by omega)).trans (words i v))
  intro i v
  have now := m.changed i (bound _ v)
  change key y (ptr (queueBase t u) i)=ParityGuard.move (roles i)
    (key z (ptr (queueBase t u) i)) (key z 12) at now
  have old : key z (ptr (queueBase t u) i)=key x (ptr (queueBase t u) i) := by
    unfold key
    rw [h.vals _ (by unfold ptr;omega),h.vals _ (by unfold ptr;omega)]
  rw [exactRole i v,old,h.amount,pay,prices _ v] at now
  exact now

theorem Plan.tickRun (sc : Scalars P) (h : Plan t u R x r a₀)
    (wide : 128≤header t) (pay : key x 10=δ) :
    ∃ y,Runs sc u (tick t) x y (463*physical u.n+83) ∧ ClockFrame t u x y ∧
      Words u.n R y (a₀.bump δ) ∧ Prices t u y (a₀.bump δ) :=
  PortRefresh.tickRun sc h.space h.arena h.size wide h.bound h.words h.prices pay

#print axioms tickRun
#print axioms Plan.tickRun

end PortRefresh
