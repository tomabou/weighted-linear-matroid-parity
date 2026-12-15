import PortChartRoundSweep
import PortChartRoundCold
import BoardPageEmpty
/-! The analytic rank is not a program counter. In particular a
same-clock operation still consumes instructions, and every positive
pulse is preceded by an actual strict sweep. Both kinds of rounds are
counted here. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
open ParityDefect (defect)
open ParityBridge (Basis)
open PortPivot (normalized)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
open PortController (span)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {xs routes : Nat→List Nat} {h : Harvest F P} {i j : Nat} {storage : Nat→Nat→List Nat}
variable {z : Frontline F P} {b : Books P} {k t d : Nat} {δ : Lex P}
open ParityGuard (Closed)
open ParityGuard ParityBud ParitySenderTrack BoardCalendar
open Station (forgetKey)
variable {l : Log F P} {q : Pocket F P} {r : Nat} {c : Cutout}

open Sweeper (Pass Clear sweep order)
open Chronicle
open PortController (grand)
variable {L:List Nat} {D E:PortLedger.Record} {label tag:Nat→Nat}
namespace RoundState
open ParityLayout (dr dc ends_len split_dummy)


theorem onPair {ps:List (Nat×Nat)} (m:i∈ends ps) :
    ∃e∈ps,i=e.1 ∨ i=e.2 := by
  induction ps with
  | nil => exact False.elim (List.not_mem_nil m)
  | cons e ps ih =>
    rcases List.mem_cons.mp m with a|m
    · exact ⟨e,List.mem_cons_self,.inl a⟩
    rcases List.mem_cons.mp m with a|m
    · exact ⟨e,List.mem_cons_self,.inr a⟩
    obtain ⟨f,mem,b⟩:=ih m
    exact ⟨f,List.mem_cons_of_mem _ mem,b⟩

theorem realCount (u:Input F P) (even:u.m%2=0) : (graph u).length=grand u := by
  have p:=ends_len (graph u)
  rw [graph,PortController.fullLabels _ even,List.length_range,←PortController.totalColumns _ even] at p
  unfold graph;omega

theorem countWait (h:Station sc u s w) (even:u.m%2=0) :
    s.desk.waiting.length≤grand u+w.cs.length := by
  let block:=s.desk.s.g.block
  let ls:=(graph u).map (fun e=>block e.1) ++ w.cs.map (fun i=>block (w.link i).1)
  have size:ls.length=grand u+w.cs.length:=by
    simp only [ls,List.length_append,List.length_map,realCount _ even]
  rw [←size]
  apply PortLedger.placed
  refine ⟨Desk.compactNd _,?_⟩
  intro l m
  obtain ⟨x,mx,_,xl⟩:=Desk.waitingEq.mp m
  rcases Slice.physical h mx with ground|dummy
  · obtain ⟨e,me,side⟩:=onPair ground
    refine List.mem_append_left _ (List.mem_map.mpr ⟨e,me,?_⟩)
    rcases side with rfl|rfl
    · exact xl
    exact (h.escrow.whole _ me).trans xl
  have det:x∈ends w.ds:=by
    apply (split_dummy w.ds).mem_iff.mp
    rw [←h.escrow.layout.1,←h.escrow.layout.2]
    exact dummy
  obtain ⟨e,me,side⟩:=onPair det
  obtain ⟨j,mj,rfl⟩:=List.mem_map.mp me
  refine List.mem_append_right _ (List.mem_map.mpr ⟨j,mj,?_⟩)
  rcases side with rfl|rfl
  · exact xl
  exact (h.escrow.inner _ mj).trans xl

theorem countAxes (h:Station sc u s w) (even:u.m%2=0) :
    s.desk.shelf.axes.length=2*(grand u+w.cs.length) := by
  have part:=h.armed.ready.table.part.length_eq
  rw [ends_len,realCount _ even,List.length_append] at part
  obtain ⟨r,c⟩:=h.escrow.layout
  have rows:=congrArg List.length r
  have cols:=congrArg List.length c
  simp only [dr,dc,Books.ds,List.length_map] at rows cols
  simp only [Shelf.axes,Shelf.rows,Shelf.cols,List.length_append]
  omega

noncomputable def bonus (s:Frontline F P) : Nat := by
  classical
  exact if s.desk.meet.isSome then if Clear s then 0 else 2
    else if s.desk.discover.isSome then 0 else 1

noncomputable def reserveRank (u:Input F P) (s:Frontline F P) (w:Books P)
    (D:PortLedger.Record) : Nat :=
  2*grand u-issuances D + (cold s w).length + dust D + s.desk.waiting.length

noncomputable def rank (u:Input F P) (s:Frontline F P) (w:Books P)
    (D:PortLedger.Record) : Nat := 3*reserveRank u s w D+bonus s

theorem bonusMax (s:Frontline F P) : bonus s≤2 := by
  unfold bonus
  split <;> split <;> decide

theorem bounded (a:RoundState sc u s w routes storage) (p:Active u s w D label) :
    rank u s w D≤30*grand u+2 ∧ s.width≤6*grand u := by
  have l:=p.hist.place.bound p.hist.valid.final a.mounted.st.escrow.unique
  have h:=countWait a.mounted.st a.even
  have t:=countAxes a.mounted.st a.even
  have c:(cold s w).length≤w.cs.length:=List.length_filter_le _ _
  have x:=p.hist.bound
  have b:=bonusMax s
  unfold rank reserveRank Frontline.width
  omega

theorem limit (a:RoundState sc u s w routes storage) (p:Active u s w D label)
    (busy:0<defect s.desk.shelf.B (graph u)) :
    rank u s w D≤32*grand u := by
  have pos:0<grand u:=by
    rw [←realCount _ a.even]
    cases e:graph u with
    | nil => rw [e] at busy;exact False.elim (Nat.lt_irrefl 0 busy)
    | cons => simp
  have size:=(bounded a p).1
  omega

theorem less {u:Input F P} (h:reserveRank u z b E<reserveRank u s w D) :
    rank u z b E<rank u s w D := by
  unfold rank
  have := bonusMax z
  omega

#print axioms onPair
#print axioms realCount
#print axioms countWait
#print axioms countAxes
#print axioms bonusMax
#print axioms bounded
#print axioms limit
#print axioms less
end RoundState
end PortChart.Exit
