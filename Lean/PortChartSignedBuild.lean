import PortScrubPlay
import PortRefreshRelocate
import PortGrowthFrame

/-! The DFS does not need an empty or all-forward forest. It reads the
actual signed predecessor, tag, side and role tapes. No sorted cue
array is assumed at entry. -/
namespace PortChart.Exit.SignedSweep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Frontline)
open PortRoster (Roster)
open PortScanArena (mark Arena)
open PortClip (Tags Live)
open PortRefresh (Plan)
open PortScrub (Sorted Surround Written)
open Sweeper (Pass Within Plays Cue deck order sweep Realized doneOnce)
open Sweeper.Driver (price)
open FiveStore (Store)
open BoardCalendar (History Log)
open PortCue (sweptBook)
open PortPivotBook (held)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {t : Table} {x y z : Ctrl F P} {R : Nat}
  {f g : Frontline F P} {w : Books P} {s e : Store F} {r : Roster}
  {V : PortPrefix.Book F P} {d : PortLedger.Record} {l : Log F P}
  {ds : List Cue} {xs : List Nat}

theorem build (a : Station sc u f w) (p : Plan t u R x r f.desk) (sign : Tags u R x f)
    (wide : 128 ≤ header t) :
    ∃ y ds, Runs sc u (PortScrub.build t) x y (598*PortBill.physical u.n+104) ∧
      Surround (PortBill.physical u.n) (mark u.n R) x y ∧
      Sorted (PortBill.physical u.n) (mark u.n R) y f ds := by
  obtain ⟨z,start,fr,init⟩ := PortScrub.seedRun sc p.space p.arena p.size
  have m : Surround (PortBill.physical u.n) (mark u.n R) x z := Surround.ofLow fr
  have move : PortRefresh.Resident t u R x z := fun i v => fr.same i (by omega)
  have a₀ := p.relocated move (by
    intro i hi
    unfold PortDeadlineMerge.key
    rw [fr.val]
    exact p.prices i hi)
  have ⟨lo,_,hi,b⟩ := p.geo wide
  have role : ∀ i,i∈f.desk.shelf.axes →
      z.index (PortScrub.roles (mark u.n R) (PortBill.physical u.n)+i)=
        PortClockShift.code (f.desk.s.g.role i) := by
    intro i hi
    rw [show PortScrub.roles (mark u.n R) (PortBill.physical u.n)=PortRole.bank u.n R by
      unfold PortScrub.roles mark PortRole.bank; omega]
    exact a₀.words i hi
  obtain ⟨y,ds,built,h,saved⟩ := PortScrub.prepareRun a p.bound init
    ⟨by omega,by unfold mark;omega⟩ (by unfold mark;omega)
    a₀.dir (m.tags b sign) p.sides a₀.encoded role
  exact ⟨y,ds,(start.seq built).mono (by omega),m.trans h,saved⟩

theorem refresh (p : Plan t u R x r f.desk) (wide : 128 ≤ header t)
    (fr : Surround (PortBill.physical u.n) (mark u.n R) x y)
    (sr : Sorted (PortBill.physical u.n) (mark u.n R) y f ds) : Plan t u R y r f.desk := by
  obtain ⟨lo,_,hi,b⟩ := p.geo wide
  have keep (i : Nat) (h : i=1 ∨ header t≤i ∧ i<R) : y.index i=x.index i :=
    fr.keep _ (by omega) (.inl (by unfold mark;omega))
  have := PortFreshBank.before t u
  have := PortScanArena.below t u
  have := p.arena.above
  have := PortScanArena.order t u
  have space : PortFreshBank.Space t u y :=
    ⟨⟨(keep _ (by omega)).trans p.space.dim,
      (keep _ (by omega)).trans p.space.pairs,p.space.small,
      by rw [keep _ (by omega)];exact p.space.room⟩,
      (keep _ (by omega)).trans p.space.rank,
      by rw [keep _ (by omega)];exact p.space.high,p.space.even,p.space.legal⟩
  refine ⟨(fr.safe wide).arena p.arena,space,(keep _ (.inl rfl)).trans p.size,
    sr.dir,?_,p.sides,p.clear,p.bound,p.words.copy (fr.same b) p.bound,?_⟩
  · intro i hi
    change i < PortBill.physical u.n at hi
    exact (keep _ (by omega)).trans (p.encoded _ hi)
  intro i hi
  unfold PortDeadlineMerge.key
  rw [fr.val]
  exact p.prices i hi

#print axioms build
#print axioms refresh
end PortChart.Exit.SignedSweep
