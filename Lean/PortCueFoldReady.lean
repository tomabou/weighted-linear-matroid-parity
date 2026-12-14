import PortCueClaims
import PortRoleFusePC

namespace PortCue
open Lean.Grind ParityCode ParityPrice
open ForestLine.Executable
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper
open PortChart.Exit.Sweeper.Evict (donors)
open PortClip (Encounter action issued released)
open PortBill (lines physical)
open PortPrefix (Book)
open BoardCalendar (Log)
open FiveStoreLayout (record empty)
open TensorBlocks (Table)
open PortRoster (Roster)
open PortChart (Labels)
open PortPivot (Bid)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3700000
set_option maxRecDepth 6500
variable {F P L : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {f : Frontline F P} {w : Books P}
  {n R i j k p b γ : Nat} {xs rs : List L} {sy E : List Nat}
  {v : Book F P} {s : FiveStore.Store F} {q : Log F P} {archive : PortPulse.Archive}
  {S : Labels} {r : PortRoster.Roster} {d : Bid} {t : Table} {x : Ctrl F P} {A : L→Nat→F}

theorem calmFresh (phase : PortChart.Exit.OpenPhase sc u f w) (clear : Clear f)
    (hit : f.desk.meet=some (i,j)) (same : f.desk.ancestorAt i=f.desk.ancestorAt j)
    {D B : Nat} (fresh : f.desk.shelf.Fresh (f.desk.tag (f.desk.indexedFork i j) D B)) :
    let post := f.fuseAt i j D B
    post.desk.s.Calm post.desk.shelf.M := by
  let c := f.desk.indexedFork i j
  let live := phase.base.armed.ready.live
  have actual := (clear.structural phase hit same).1
  change ((f.desk.route f.mark c).apply f.desk c D B).s.Calm
    ((f.desk.route f.mark c).apply f.desk c D B).shelf.M
  rw [actual]
  have out := live.clipped rfl rfl (live.forkRead hit same) hit fresh
  exact out.1.exactMeet.mp out.2

theorem foldedClaims (phase : PortChart.Exit.OpenPhase sc u f w) (clear : Clear f)
    (hit : f.desk.meet=some (i,j)) (same : f.desk.ancestorAt i=f.desk.ancestorAt j)
    (fresh : f.desk.shelf.Fresh (f.desk.tag (f.desk.indexedFork i j) (2*k) (2*k+1)))
    (small : ∀ a∈f.desk.shelf.axes,f.desk.s.g.block a<physical u.n)
    (old : ActiveClaims f.desk f.mark (v.log.edits.foldl record empty)) :
    let g := f.fuseAt i j (2*k) (2*k+1)
    let w₁ := PortPulseRetire.retired (PortClip.append v (action s q f i j k p) b) (released u f i j) γ
    ActiveClaims g.desk g.mark (w₁.log.edits.foldl record empty) := by
  let c := f.desk.indexedFork i j
  let live := phase.base.armed.ready.live
  have actual := (clear.structural phase hit same).1
  have fork := live.forkRead hit same
  have plan := live.book.plan rfl rfl fork (live.free fresh)
  have ok := old.fold fresh plan
  change ActiveClaims ((f.desk.route f.mark c).apply f.desk c (2*k) (2*k+1))
    ((f.desk.route f.mark c).next f.desk c (2*k+1) f.mark) _
  rw [actual]
  change ActiveClaims (f.desk.clip c (2*k) (2*k+1))
    (Desk.Response.fuse.next f.desk c (2*k+1) f.mark)
    (((v.log.edits++[action s q f i j k p])++PortPulseRetire.ops F (released u f i j)).foldl record empty)
  rw [List.foldl_append,List.foldl_append]
  have names (d : Nat) : d∈released u f i j ↔ d∈donors f.desk f.mark c := by
    constructor
    · intro m
      obtain ⟨key,kr,pick⟩ := List.mem_filterMap.mp m
      unfold PortChart.Exit.Sweeper.Evict.pick at pick
      split at pick
      · rename_i inside
        exact List.mem_filterMap.mpr ⟨key,inside,pick⟩
      contradiction
    intro m
    obtain ⟨key,inside,mark⟩ := List.mem_filterMap.mp m
    have info := phase.base.escrow.marks _ _ mark
    have range : key<physical u.n := info.2.1 ▸ small _ info.1
    exact List.mem_filterMap.mpr ⟨key,List.mem_range.mpr range,
      (ite_eq_left inside).trans mark⟩
  have move (q : FiveStoreLayout.Book) :
      (PortPulseRetire.ops F (released u f i j)).foldl record q =
        (PortPulseRetire.ops F (donors f.desk f.mark c)).foldl record q := by
    rw [retireShape,retireShape]
    congr 1 <;> apply List.filter_congr <;> intro p _ <;> apply Bool.eq_iff_iff.mpr <;> simp [names p.1]
  rw [move]
  exact ok

#print axioms calmFresh
#print axioms foldedClaims
end PortCue
