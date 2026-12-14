import PortRefreshTick

/-! Every input of the universal panel reader survives cap scratch
allocation. This checks the whole dynamic directory and free pool,
not just the endpoint list. -/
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
variable {a₀ : Desk F P} {δ : Lex P}

/-- Preserve roster, directory, free-pair space, and roles, allowing
all transient indices past the end of the role words to change. -/
def Resident (t : Table) (u : Input F P) (R : Nat) (x y : Ctrl F P) :=
  ∀ i, i=1 ∨ header t≤i ∧ i<R+281*physical u.n → y.index i=x.index i

theorem Resident.metadata (g : Resident t u R x y)
    (ar : Arena t u R x) (s : PortFreshBank.Space t u x) :
    Arena t u R y ∧ PortFreshBank.Space t u y := by
  have := PortFreshBank.before t u
  have := PortScanArena.below t u
  have := PortScanArena.order t u
  have := ar.above
  have a := g (header t) (by omega)
  have b := g (header t+1) (by omega)
  refine ⟨⟨ar.above,by rw [b];exact ar.safe,(g _ (by omega)).trans ar.first,
    (g _ (by omega)).trans ar.last⟩,⟨a.trans s.dim,
    (g _ (by omega)).trans s.pairs,s.small,by rw [b];exact s.room⟩,
    (g _ (by omega)).trans s.rank,by rw [b];exact s.high,s.even,s.legal⟩

theorem Plan.relocated (h : Plan t u R x r a₀)
    (g : Resident t u R x y) (price : Prices t u y a₀) :
    Plan t u R y r a₀ := by
  have m := g.metadata h.arena h.space
  have := PortFreshBank.before t u
  have := PortScanArena.order t u
  have := h.arena.above
  have dir := h.dir.copy (y:=y) (fun i lo hi=>g _ (by
    unfold PortArm.limit PortScanArena.mark at *;omega))
  refine ⟨m.1,m.2,(g 1 (.inl rfl)).trans h.size,dir,?_,h.sides,h.clear,h.bound,
    h.words.copy (fun i lo hi=>g _ (by unfold PortRole.bank at *;omega)) h.bound,price⟩
  intro i hi
  change i<physical u.n at hi
  exact (g _ (by omega)).trans (h.encoded _ hi)

theorem Plan.bumped (h : Plan t u R x r a₀) (wide : 128≤header t)
    (g : ClockFrame t u x y) (new : Prices t u y (a₀.bump δ)) :
    Plan t u R y r (a₀.bump δ) := by
  have := PortRole.space h.arena wide
  have := PortScanArena.order t u
  have hold : Resident t u R x y := fun i v=>g.fix i (by omega)
  have m := hold.metadata h.arena h.space
  have dir := h.dir.copy (y:=y) (fun i lo _=>g.fix i (by
    unfold mark at lo;omega))
  refine ⟨m.1,m.2,(hold 1 (.inl rfl)).trans h.size,?_,?_,h.sides,h.clear,h.bound,?_,new⟩
  · exact ⟨dir.slots,dir.links.prev,dir.links.gate,dir.links.name⟩
  · intro i hi
    exact (g.fix _ (by omega)).trans (h.encoded _ hi)
  · exact h.words.copy (fun i lo _=>g.fix _ (by
      unfold PortRole.bank at lo;omega)) h.bound

#print axioms Resident.metadata
#print axioms Plan.relocated
#print axioms Plan.bumped

end PortRefresh
