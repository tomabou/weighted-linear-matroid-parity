import WordGaugePacked
/-! Exact old-key and old-endpoint maps at restart. In an odd turn the
two fresh aliases *must swap*, even though compact links are even/odd. -/
namespace WordOrbit.Packed
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open PortLedger (Record)
open WordRelative.Source Reopen WordOrbit.Address
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E G : Record} {bs : List Bill}
  {N i j k d n : Nat} {s : Frontline F P} {w v : Books P}
  {T : TensorBlocks.Table} {c : Cursor sc u}

variable {h : Harvest F P} {routes : Nat→List Nat}
open PortChart.Exit.Compact
def old (h : Harvest F P) := (cut (reserve h.board)).get
def previous (h : Harvest F P) (u : Input F P) (i : Nat) :=
  h.ledger.copied h.front.desk.vacant ((axis (span u) (reserve h.board)).get i)
def flip (h : Harvest F P) (k : Nat) :=
  decide ((h.board.active k).row=(h.board.gate k).col)

theorem back (a : h.Restart sc u routes) (mj : j<(reserve h.board).cs.length) :
    old h j∈h.ledger.cs := by
  have idx := Indexed.station a.present.base a.present.even
  exact a.contact.annotation.rosterOrder.subset (idx.recoverCut mj)

theorem onReal (a : h.Restart sc u routes) (mi : i<span u) :
    previous h u i=i := by
  have idx := Indexed.station a.present.base a.present.even
  have before := Indexed.station a.contact.phase.base a.contact.phase.even
  have mem := before.all.subset (List.mem_append_left _ (List.mem_range.mpr mi))
  unfold previous
  rw [idx.fixedBack mi]
  exact h.ledger.present (a:=h.front.desk) mem

theorem turn {Q : Type} (b : Proposal F Q) (k : Nat) :
    ((b.active k).row=(b.gate k).row ∧ (b.active k).col=(b.gate k).col) ∨
    ((b.active k).row=(b.gate k).col ∧ (b.active k).col=(b.gate k).row) := by
  unfold Proposal.active ParityConnectSlots.prepare ParityConnectGate.turn
  split
  · exact .inl ⟨rfl,rfl⟩
  split
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨rfl,rfl⟩

theorem twinOld (a : h.Restart sc u routes) (mk : k∈h.ledger.cs) :
    let W:=h.ledger
    let c:=W.copied h.front.desk.vacant
    (c (W.namesGate h.front.desk.vacant h.walk k).row=(W.link k).1 ∧
     c (W.namesGate h.front.desk.vacant h.walk k).col=(W.link k).2) ∧
    (c (twin h.board k).1,c (twin h.board k).2) =
      if flip h k then ((W.link k).2,(W.link k).1) else W.link k := by
  have t := a.contact.phase.base.escrow.toNetwork
  have ga := t.gateway h.walk mk
  have pr := t.proxy h.walk mk
  have l : h.ledger.copied h.front.desk.vacant (h.board.gate k).row=(h.ledger.link k).1 :=
    (congrArg _ ga.1).trans pr.1
  have r : h.ledger.copied h.front.desk.vacant (h.board.gate k).col=(h.ledger.link k).2 :=
    (congrArg _ ga.2.1).trans pr.2
  refine ⟨⟨l,r⟩,?_⟩
  have ne : (h.board.gate k).row≠(h.board.gate k).col := by
    intro eq
    rw [eq,r] at l
    exact ((t.own _ mk _ mk).mpr rfl) (congrArg _ l.symm)
  unfold twin flip
  rcases turn h.board k with ⟨e,f⟩|⟨e,f⟩
  · simp only [e,f,l,r,decide_eq_true_eq,ite_eq_right ne]
  simp only [e,f,l,r,decide_eq_true_eq,ite_true]

theorem couple (a : h.Restart sc u routes) (mj : j<(reserve h.board).cs.length) :
    let k:=old h j
    let z:=h.ledger.link k
    (previous h u (span u+2*j),previous h u (span u+2*j+1)) =
      if flip h k then (z.2,z.1) else z := by
  have idx := Indexed.station a.present.base a.present.even
  have mk := idx.recoverCut mj
  have ⟨l,r⟩ := idx.links mk
  rw [(cut (reserve h.board)).encode] at l r
  unfold previous
  rw [←r,←l,(axis (span u) (reserve h.board)).decode,(axis (span u) (reserve h.board)).decode]
  exact (twinOld a (back a mj)).2

theorem priorAxis (a : h.Restart sc u routes)
    (mi : i<span u+2*(reserve h.board).cs.length) :
    previous h u i∈h.front.desk.shelf.axes := by
  by_cases mr : i<span u
  · rw [onReal a mr]
    have before := Indexed.station a.contact.phase.base a.contact.phase.even
    exact before.all.subset (List.mem_append_left _ (List.mem_range.mpr mr))
  let j:=(i-span u)/2
  have mj : j<(reserve h.board).cs.length := by unfold j;omega
  have ⟨l,r⟩ := a.contact.phase.base.escrow.axes (back a mj)
  have c:=couple a mj
  dsimp only at c
  have e : i=span u+2*j ∨ i=span u+2*j+1 := by unfold j;omega
  split at c <;> rw [Prod.ext_iff] at c <;> rcases e with e|e
  all_goals dsimp only at c;rw [e];first | rw [c.1];assumption | rw [c.2];assumption

theorem maskBack (a : h.Restart sc u routes)
    (mi : i<span u+2*(reserve h.board).cs.length) (j : Nat) :
    (accounts (span u) (reserve h.board)).sets j i=
      h.ledger.sets (old h j) (previous h u i) := by
  have idx := Indexed.station a.present.base a.present.even
  have m := idx.recoverAxis mi
  change (axis (span u) (reserve h.board)).get i∈(Gauge.Heritage.post h routes).axes at m
  rw [a.tour.toLayout.axes] at m
  exact maskAxis h.board (old h j) m

#print axioms couple
#print axioms maskBack
end WordOrbit.Packed
