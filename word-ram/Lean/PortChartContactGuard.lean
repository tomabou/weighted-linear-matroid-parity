import PortChartContactRestart
import PortChartRebase
import ParityShieldRound

/-!
# No old interior site with a tight price to the outer bud can face out
The same condition is used on both row/column orientations. Contact
to the bud itself is governed by Double, and contacts anywhere else by
the nonzero signed code of a visible site.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ParityShieldRound ParityShieldCarry ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

theorem Harvest.Contact.sealedSite (a : h.Contact sc u) (p : Folios sc u h.front h.ledger routes)
    (both : Double h.front.desk.shelf h.ledger) (m : k∈h.ledger.cs)
    (inside : h.ledger.sets k i=true) (off : i≠tip h.ledger k)
    (tight : sep h.ledger.sets h.ledger.q h.ledger.cs i (bud h.ledger k) =
      h.ledger.p i+h.ledger.p (bud h.ledger k))
    (out : h.ledger.sets k j=false) (hit : Touch h.front.desk.shelf.M i j) : False := by
  by_cases same : j=bud h.ledger k
  · subst j
    exact off (both _ m i inside (Or.symm hit))
  have att : exposed h.front.desk.shelf h.ledger k i :=
    ⟨j, by simp [cabin,out,same],hit⟩
  obtain ⟨n,live,norm,price⟩ := (p.stored _ m).1.node
  have here := (live i).mpr ((p.stored _ m).2 i inside att)
  have nz := PortChartRebase.nonzero (norm i here) (price i here)
  have zero := (Docket.originalContact a).noBud m inside tight
  exact nz (congrArg (fun ξ : Lex P=>ξ.aux) zero)

theorem Harvest.Contact.oldTip (a : h.Contact sc u) (m : k∈h.board.old) :
    let e := h.board.gate k
    tip h.ledger k=(if e.tipRow then e.row else e.col) ∧
      bud h.ledger k=(if e.tipRow then e.col else e.row) := by
  obtain ⟨row,col⟩ := pinnedContact a m
  have side := (ParityConnectGate.side
    (a.annotation.scan.ports _ (List.mem_append_left _ m))).1
  rw [row] at side
  have on : h.ledger.sets k (h.ledger.link k).1=(h.board.gate k).tipRow :=
    (h.ledger.oldZone (a:=h.front.desk)
      (a.phase.base.escrow.toNetwork.axes (labelContact a m)).1 _).symm.trans side
  simp only [tip,bud,on,row,col,and_self]

theorem Harvest.Contact.shut (a : h.Contact sc u) (p : Folios sc u h.front h.ledger routes)
    (both : Double h.front.desk.shelf h.ledger) (m : k∈h.board.old)
    (inn : inside (h.board.gate k) i) (notTip : i≠tip h.ledger k)
    (price : h.board.amount i (bud h.ledger k)=h.board.a i+h.board.a (bud h.ledger k))
    (external : ¬inside (h.board.gate k) j) (hit : Touch h.board.M i j) : False := by
  have key := labelContact a m
  have eq := (a.annotation.scan.ports _ (List.mem_append_left _ m)).same
  have ⟨i₁,j₁⟩:=Shelf.places a.phase.base.armed.ready.live.sparse hit
  have yes : h.ledger.sets k i=true :=
    (h.ledger.oldZone (a:=h.front.desk) i₁ _).symm.trans ((eq i).mp inn)
  have no : h.ledger.sets k j=false := Bool.eq_false_iff.mpr (fun e=>
    external ((eq j).mpr ((h.ledger.oldZone (a:=h.front.desk) j₁ _).trans e)))
  have identity : h.board.amount i (bud h.ledger k)=
      sep h.ledger.sets h.ledger.q h.ledger.cs i (bud h.ledger k) :=
    h.ledger.zonesSep (a:=h.front.desk) i₁ (a.phase.base.escrow.toNetwork.stalk key).1
  exact a.sealedSite p both key yes notTip (identity.symm.trans price) no hit

theorem Harvest.Contact.guard (a : h.Contact sc u) (p : Folios sc u h.front h.ledger routes)
    (both : Double h.front.desk.shelf h.ledger) :
    ∀ z∈h.board.oldGates,Guard h.board.M h.board.beforeRows h.board.beforeCols
      (sep a.annotation.d.S a.annotation.d.q a.annotation.d.cs) a.annotation.d.h z := by
  intro z mz
  obtain ⟨k,m,rfl⟩:=List.mem_map.mp mz
  rw [a.annotation.S,a.annotation.q,a.annotation.cs,a.annotation.price]
  obtain ⟨insideEq,outEq⟩:=a.oldTip m
  constructor
  · intro orientation i _ use tight j _ external
    rw [ite_eq_left orientation] at insideEq outEq
    apply Classical.byContradiction
    intro hit
    apply a.shut p both m (i:=i) (j:=j) (use.1.trans orientation.symm)
      (by rw [insideEq];exact use.2) _ external (.inl hit)
    rw [outEq];exact tight
  intro orientation j _ use tight i _ external
  rw [ite_eq_right (by rw [orientation];decide)] at insideEq outEq
  apply Classical.byContradiction
  intro hit
  apply a.shut p both m (i:=j) (j:=i) (use.1.trans orientation.symm)
    (by rw [insideEq];exact use.2) _ external (.inr hit)
  rw [outEq,Proposal.amount,ParityTight.sep_symm]
  grind only

#print axioms Harvest.Contact.sealedSite
#print axioms Harvest.Contact.oldTip
#print axioms Harvest.Contact.shut
#print axioms Harvest.Contact.guard
end PortChart.Exit
