import PortChartBusy
import PortChartClosedPrice

namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

open ParityBR ParityBRUnique ParitySenderCuts
variable {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}


open SinglePortStart PortController ParityDefect
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  [LT P] [Std.LawfulOrderLT P] {h : Harvest F P}

omit [DecidableEq P] in
theorem Bountiful.trunk (p : Bountiful u s.desk s.mark w xs) (a : Station sc u s w)
    (f : Forward s.desk s.mark)
    (r : Way a.armed.ready.live.family i L j) :
    Occupies u w (L.flatMap (fun y=>(notes s.desk s.mark xs).I y ++ (notes s.desk s.mark xs).J y)) := by
  induction r with
  | last => intro i m;exact nomatch m
  | next m e _ ih => exact (p.nonroot a f m e).append ih

omit [DecidableEq P] in
theorem Bountiful.arm (p : Bountiful u s.desk s.mark w xs) (a : Station sc u s w)
    (f : Forward s.desk s.mark) (m : s.desk.s.g.role i=.plus) :
    Occupies u w ((notes s.desk s.mark xs).armAt s.desk i) := by
  have v := a.armed.ready.live
  obtain ⟨root,way⟩ := generated v.family m
  rw [Diary.armAt,v.trackRead m]
  exact (Bountiful.atOrigin a (ParitySenderTrack.start way) root).append (p.trunk a f way)

def Harvest.Busy (h : Harvest F P) (u : Input F P) := Occupies u h.ledger h.walk

theorem harvestBusy (base : OpenPhase sc u s w) (cl : Sweeper.Clear s)
    (cab : Cabinet s w) (paid : w.paidAll) (prev : Bountiful u s.desk s.mark w xs) :
    (harvest sc s w xs).Busy u := by
  have ok := harvestSound base cl cab paid prev.wards
  have q : Bountiful u (harvest sc s w xs).front.desk (harvest sc s w xs).front.mark
      (harvest sc s w xs).ledger (Sweeper.record pencil sc (3*s.width) s w xs) :=
    Sweeper.carry (x:=xs) (trackBusy sc u) base cl cab paid prev
  obtain ⟨⟨_,mx,my⟩,_⟩ := ok.phase.base.armed.ready.live.found ok.collision
  exact (q.arm ok.phase.base ok.phase.forward mx).append (q.arm ok.phase.base ok.phase.forward my)

variable {T : TensorBlocks.Table} {program : Cmd} {D : Job F P} {y₀ : Ctrl F P}
theorem readBusy (boot : PortWeighted.Started T program D y₀) :
    (readHarvest T D.u D.sc y₀).Busy D.u := by
  have stage := OpenPhase.actual boot
  apply harvestBusy stage _ (Cabinet.empty rfl) _ (Bountiful.first stage.base.ports rfl)
  · intro i r ok;exact nomatch ok.2.2
  intro k m;exact nomatch m


def Harvest.cutReal (h : Harvest F P) (k : Nat) :=
  (h.board.R++h.board.Z).filter (h.board.zones k)

omit [LT P] [Std.LawfulOrderLT P] in
theorem Harvest.Sound.selectedReal (a : h.Sound sc u s w) :
    i∈h.board.R++h.board.Z ↔ i∈ends (graph u) ∧ i∈h.walk := by
  change i∈take h.front.desk.shelf.B h.walk++take h.front.desk.shelf.N h.walk ↔ _
  rw [a.phase.base.armed.ready.table.part.mem_iff]
  simp only [take,List.mem_filter,decide_eq_true_eq,List.mem_append]
  grind only

omit [LT P] [Std.LawfulOrderLT P] in
theorem Harvest.Sound.realZone (a : h.Sound sc u s w) (mi : i∈ends (graph u)) :
    h.board.zones k i = h.ledger.sets k i :=
  h.ledger.oldZone (a:=h.front.desk)
    (Desk.realAxis (a.phase.base.armed.ready.table.part.subset mi)) k

theorem Harvest.Sound.occupied (a : h.Sound sc u s w) (busy : h.Busy u)
    (mk : k∈h.board.new) : h.cutReal k ≠ [] := by
  have m : k∈h.ledger.cs := (a.visitedFee mk).1
  have first : (h.ledger.link k).1∈h.walk := by
    change k∈ h.ledger.cs.reverse.filter
      (fun k=>decide ((h.ledger.link k).1∈h.walk ∧ h.ledger.q k≠0)) at mk
    exact (_root_.of_decide_eq_true (List.mem_filter.mp mk).2).1
  have ne := (a.visited.crosses a.phase.base.escrow.toNetwork m).mpr first
  intro eq
  apply ne
  apply (ParityTight.zero _).mpr
  intro i mi inside
  obtain ⟨j,mj,g,z⟩ := busy i mi
  exact (List.filter_eq_nil_iff.mp eq) _ (a.selectedReal.mpr ⟨g,mj⟩)
    ((a.realZone g).trans (z k m inside))

variable {e : Nat×Nat}

theorem Harvest.Sound.interiorPair (a : h.Sound sc u s w) (mk : k∈h.board.cs)
    (me : e∈graph u) (inside : h.board.zones k e.1=true) :
    single h.board.B e=false ∧ single (h.board.R++h.board.Z) e=false ∧
    single h.board.B' e=false := by
  have quiet : single h.board.B e=false := by
    apply Bool.eq_false_iff.mpr
    intro one
    have off := a.phase.base.ports.unmarked a.phase.base.escrow.toNetwork
      (a.phase.free _ me one) mk
    exact Bool.false_ne_true (off.symm.trans ((a.realZone (bothEnds me).1).symm.trans inside))
  have full : single (h.board.R++h.board.Z) e=false := by
    obtain ⟨x,y,_,eq,l,r⟩ := (a.cards.twoLess a.phase.base.escrow a.phase.base.armed.ready
      a.collision a.distinct).1
    change (graph u).filter (single (h.board.R++h.board.Z)) = [x,y] at eq
    apply Bool.eq_false_iff.mpr
    intro one
    have here : e∈(graph u).filter (single (h.board.R++h.board.Z)) :=
      List.mem_filter.mpr ⟨me,one⟩
    rw [eq] at here
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl|rfl
    · exact Bool.false_ne_true (quiet.symm.trans l)
    exact Bool.false_ne_true (quiet.symm.trans r)
  exact ⟨quiet,full,by rw [toggle_pair a.annotation.plan.labels,quiet,full];rfl⟩

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [Std.IsLinearOrder P]
     [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem notSplit (m : single L e=false) : e.1∈L ↔ e.2∈L := by
  by_cases x : e.1∈L <;> by_cases y : e.2∈L <;> simp [ParityDefect.single,x,y] at m ⊢

theorem Harvest.Sound.closedPairs (a : h.Sound sc u s w) (mk : k∈h.board.cs)
    (me : e∈graph u) : e.1∈h.cutReal k ↔ e.2∈h.cutReal k := by
  have same : h.board.zones k e.1=h.board.zones k e.2 := by
    rw [a.realZone (bothEnds me).1,a.realZone (bothEnds me).2]
    exact a.phase.base.escrow.toNetwork.real k mk e me
  simp only [Harvest.cutReal,List.mem_filter,←same]
  by_cases yes : h.board.zones k e.1=true
  · rw [notSplit (a.interiorPair mk me yes).2.1]
  simp [yes]

theorem Harvest.Sound.paidPair (a : h.Sound sc u s w) (mk : k∈h.board.cs)
    (me : e∈graph u) (m : e.1∈h.cutReal k) :
    h.board.signed e.1 + h.board.signed e.2 = tagged sc u e ∨
    h.board.signed e.1 + h.board.signed e.2 = -tagged sc u e := by
  have after := notSplit (a.interiorPair mk me (List.mem_filter.mp m).2).2.2
  have rows : e.1∈h.board.rows ↔ e.2∈h.board.rows :=
    (rackRows h.board).mem_iff.symm.trans ((a.vault.realRow (bothEnds me).1).trans
      (after.trans ((a.vault.realRow (bothEnds me).2).symm.trans (rackRows h.board).mem_iff)))
  have c := a.df1 _ me
  simp only [ParityPivotDual.col,rows] at c
  split at c <;> grind only

theorem Harvest.Sound.visitedNonzero (a : h.Sound sc u s w) (busy : h.Busy u)
    (mk : k∈h.board.new) :
    price h.board.signed ((h.board.R++h.board.Z).filter (h.board.zones k)) ≠ 0 := by
  have m := (a.visitedFee mk).1
  have nd : (h.board.R++h.board.Z).Nodup :=
    ((List.sublist_append_left _ _).append (List.sublist_append_left _ _)).nodup a.exact.2.2.2.1
  exact PortChartClosedPrice.nonzero a.phase.even (List.filter_sublist.nodup nd) (a.occupied busy mk)
    (fun _ x=>(a.selectedReal.mp (List.mem_filter.mp x).1).1)
    (fun _ me=>a.closedPairs m me) (fun _ me=>a.paidPair m me)


#print axioms Bountiful.trunk
#print axioms Bountiful.arm
#print axioms harvestBusy
#print axioms readBusy
#print axioms Harvest.Sound.selectedReal
#print axioms Harvest.Sound.realZone
#print axioms Harvest.Sound.occupied
#print axioms Harvest.Sound.interiorPair
#print axioms notSplit
#print axioms Harvest.Sound.closedPairs
#print axioms Harvest.Sound.paidPair
#print axioms Harvest.Sound.visitedNonzero
end PortChart.Exit
