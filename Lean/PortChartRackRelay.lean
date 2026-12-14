import PortChartRackRoots

namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
   ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}


variable {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}

open SinglePortStart PortController ParityDefect
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  {z : Frontline F P} {v : Books P} {n m l : Nat}

variable [LT P] [Std.LawfulOrderLT P] {h : Harvest F P}
open ParityPivotDual (col)
variable {g : ForestLine.Executable.Shelf F}

open ParityPriceRead (Enc)
open ParityGrowth (sign)
open ForestLine (coeff mate)
variable {e : Nat×Nat} {t : Nat}

variable {T : TensorBlocks.Table} {program : Cmd} {D : Job F P} {y₀ : Ctrl F P}

omit [LT P] [Std.LawfulOrderLT P] [OrderedAdd P] [Std.IsLinearOrder P] [DecidableEq P] in
theorem OpenPhase.mute (a : OpenPhase sc u s w) (me : e∈graph u)
    (one : single s.desk.shelf.B e=true) : Mute s.desk.shelf.M e.2 := by
  let q := a.base
  have ne := (q.escrow.single_iff q.armed.ready.table q.armed.ready.side me).mp one
  have h := q.plain.align _ me (a.free _ me one)
  have no := (h.resolve_left (fun z=>ne z.1)).2.2.2.2
  exact fun j=>⟨Classical.byContradiction (fun nz=>no j (.inl nz)),
    Classical.byContradiction (fun nz=>no j (.inr nz))⟩

omit [LT P] [Std.LawfulOrderLT P] [OrderedAdd P] [Std.IsLinearOrder P] [DecidableEq P] in
theorem OpenPhase.preserved (a : OpenPhase sc u s w) (me : e∈graph u)
    (one : single s.desk.shelf.B e=true) (mi : i=e.1 ∨ i=e.2) :
    s.desk.s.g.h i=w.p i := by
  have rate:=a.base.escrow.ledger.prices _ (a.base.armed.ready.live.book.candidate
    (a.speaking me one i mi))
  have off : s.mark (s.desk.s.g.block i)=none := by
    rcases mi with rfl|rfl
    · exact a.free _ me one
    rw [←a.base.escrow.whole _ me];exact a.free _ me one
  have no : ∀ k∈w.cs,w.sets k i=false :=
    fun _ m=>a.base.ports.unmarked a.base.escrow.toNetwork off m
  have z : ParityShieldPort.depth w.sets w.q w.cs i=0 := by
    generalize w.cs=ks at no ⊢
    induction ks with
    | nil=>rfl
    | cons k ks ih=>
      rw [ParityShieldPort.depth,no k List.mem_cons_self,ite_eq_right Bool.false_ne_true,
        ih (fun _ m=>no _ (List.mem_cons_of_mem _ m))]
      grind
  rw [rate,ParityProgressWitness.height,z]
  grind

theorem Harvest.Sound.leftover (a : h.Sound sc u s w) (me : e∈graph u)
    (one : single h.board.B' e=true) :
    single h.board.B e=true ∧ e.1∉h.board.R++h.board.Z ∧ e.2∉h.board.R++h.board.Z := by
  let q := a.annotation
  obtain ⟨x,y,_,eq,l,r⟩ := (a.cards.twoLess a.phase.base.escrow a.phase.base.armed.ready
    a.collision a.distinct).1
  change (graph u).filter (single (h.board.R++h.board.Z)) = [x,y] at eq
  have unchosen : single (h.board.R++h.board.Z) e=false := by
    apply Bool.eq_false_iff.mpr
    intro crossed
    have m : e ∈ (graph u).filter (single (h.board.R++h.board.Z)) := List.mem_filter.mpr ⟨me,crossed⟩
    rw [eq] at m
    have yes : single h.board.B e=true := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact l
      exact r
    rw [toggle_pair q.plan.labels,yes,crossed] at one
    contradiction
  rw [toggle_pair q.plan.labels,unchosen,Bool.xor_false] at one
  have quiet := a.phase.mute me one
  have silent : Mute h.board.M e.2:=quiet
  have off : e.2∉h.board.R++h.board.Z := by
    intro m
    rcases List.mem_append.mp m with r|z
    · exact (q.only.1.row _ (List.mem_append_left _ r)).2.2 (silent _).1
    obtain ⟨m,eq⟩ := q.only.1.col _ (List.mem_append_left _ z)
    have ne := (q.only.1.row _ m).2.2
    rw [eq] at ne
    exact ne (silent _).2
  rw [single,_root_.decide_eq_false off,Bool.xor_false] at unchosen
  exact ⟨one,of_decide_eq_false unchosen,off⟩

theorem Harvest.Sound.unchanged (a : h.Sound sc u s w) (me : e∈graph u)
    (one : single h.board.B' e=true) (mi : i=e.1 ∨ i=e.2) :
    (i∈h.board.B' ↔ i∈h.board.B) ∧ h.board.signed i=h.front.desk.s.g.h i := by
  obtain ⟨old,nx,ny⟩ := a.leftover me one
  have absent : i∉h.board.R++h.board.Z := by rcases mi with rfl|rfl <;> assumption
  have eq := toggle a.annotation.plan.labels i
  rw [_root_.decide_eq_false absent,Bool.xor_false] at eq
  have r : i∈h.board.B' ↔ i∈h.board.B := of_decide_eq_true (by simp [eq])
  have m := ParityTight.ends_iff.mpr ⟨e,me,mi⟩
  have paid := a.weight m
  have prior := a.phase.preserved me old mi
  have marked := a.phase.base.escrow.flag a.phase.base.armed.ready.table a.phase.base.armed.ready.side m
  have inside : i∈h.front.desk.shelf.rows ↔ i∈h.board.B :=
    (rowBit a.phase.base.armed.ready.side
      (Desk.realAxis (a.phase.base.armed.ready.table.part.subset m))).trans
      (by rw [←marked,decide_eq_true_eq]; rfl)
  have fresh : i∈h.board.rows ↔ i∈h.board.B' :=
    (rackRows h.board).mem_iff.symm.trans (a.vault.realRow m)
  refine ⟨r,?_⟩
  simp only [col,fresh,r,inside] at paid
  split at paid <;> grind only

theorem Harvest.Sound.residual (a : h.Sound sc u s w)
    (base : OpenPhase sc u s w) (first : Roots sc u s) :
    Residual sc u (rack h.board) (reserve h.board) h.front.desk.s.origin := by
  obtain ⟨_,_,_,go,_⟩ := a.measure
  have atMeet:=go.roots base first
  intro e me one
  have q:=a.annotation
  have old:=(a.leftover me one).1
  have ⟨out,p⟩:=atMeet e me old
  have previous:=a.phase.base.armed.ready.table
  have mem := bothEnds me
  refine ⟨?_,fun v=>out ((a.unchanged me one (.inr rfl)).1.mp v),?_,?_⟩
  · intro k mk
    have x := (a.vault.grounded.part.subset mem.1)
    have here : e.1∈(rack h.board).axes := by
      rcases List.mem_append.mp x with m|m
      · exact List.mem_append_left _ (List.mem_append_left _ m)
      exact List.mem_append_right _ (List.mem_append_left _ m)
    have bare := a.phase.base.ports.unmarked a.phase.base.escrow.toNetwork
      (a.phase.free _ me old) (q.rosterOrder.subset mk)
    have q₀ := h.ledger.oldZone (a:=h.front.desk) (Desk.realAxis (previous.part.subset mem.1)) k
    exact (maskAxis h.board k here).trans (q₀.trans bare)
  · have dead := q.mute a.capital (previous.part.subset mem.2) (a.phase.mute me old)
    exact fun i=>(dead i).2
  intro i mi
  have ⟨same,eq⟩:=a.unchanged me one mi
  obtain ⟨k,mk⟩ := PortPivot.aligned a.phase.even e me
  have key : e=pair (i/2) := by
    rw [mk] at mi ⊢
    simp only [pair] at mi
    rw [show i/2=k by omega]
  have yes : ParityGrowth.source h.board.B' (i/2)=true := by
    rw [ParityGrowth.source,←key];exact one
  have was : ParityGrowth.source h.board.B (i/2)=true := by
    rw [ParityGrowth.source,←key];exact old
  have equal : ForestPlain.piece h.board.B' i = ForestPlain.piece h.board.B i := by
    simp only [ForestPlain.piece,yes,was,ite_true,sign,same]
  change Enc sc (h.board.signed i-h.front.desk.s.origin)
    (ParityRoute.code (ForestPlain.piece h.board.B' i) _)
  rw [eq,equal]
  exact p i mi

theorem residualStart (boot : PortWeighted.Started T program D y₀) :
    let h:=readHarvest T D.u D.sc y₀
    Residual D.sc D.u (rack h.board) (reserve h.board) h.front.desk.s.origin :=
  (readSound boot).residual (OpenPhase.actual boot) (rootsStart boot)

#print axioms OpenPhase.mute
#print axioms OpenPhase.preserved
#print axioms Harvest.Sound.leftover
#print axioms Harvest.Sound.unchanged
#print axioms Harvest.Sound.residual
#print axioms residualStart
end PortChart.Exit
