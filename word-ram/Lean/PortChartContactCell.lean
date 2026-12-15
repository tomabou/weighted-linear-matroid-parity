import PortChartContactGuard

/-! A retained cut sees exactly its old tight matrix, even inside
a touched ancestor. First use positive slack at the absent interior
of the augmentation, then the old gate guard on the actual cleanup,
and finally the nested gauge order. We do not claim equality of
non-tight coefficients. -/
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

theorem Harvest.Contact.untouchedInner (a : h.Contact sc u) (m : k∈h.board.old) :
    Kept (rack h.board) (post h routes) (reserve h.board) k := by
  let v := reserve h.board
  let R := fun (g : Tray F) l=>l∈h.board.old → Kept (rack h.board) g v l
  have reg : Stable v R := fun step ok old=>(ok old).trans step
  have run : Rule sc u v (selector h) (rack h.board) R := by
    intro g l tail reach _ _ _ old
    unfold v
    rw [(untouchedContact a old reach).2]
    exact Kept.refl _ _ _
  rw [postEq]
  exact certify a.vault reg run k (a.annotation.rosterOrder.mem_iff.mpr (labelContact a m)) m

theorem Harvest.Contact.interiorCut (a : h.Contact sc u) (m : k∈h.board.old)
    (mi : h.ledger.sets k i=true) (mj : h.ledger.sets k j=true) :
    ParityShieldRound.interior a.annotation.d h.board.Z h.board.W h.board.newGates k i j := by
  let b:=h.board
  let ann:=a.annotation
  have flags:=ann.scan.ports k (List.mem_append_left _ m)
  have ci:= (flags.same i).mp (insideOldContact a m mi)
  have cj:= (flags.same j).mp (insideOldContact a m mj)
  have ext := ParityConnect.exterior ann.labels m
  rw [ann.S] at ext
  have away (x : Nat) (atGate : x∈b.C++b.T) : b.zones k x=false :=
    Bool.eq_false_iff.mpr (fun on=>ext x atGate ((flags.same x).mpr on))
  unfold ParityShieldRound.interior
  rw [a.annotation.S,a.annotation.q,a.annotation.cs,ci,cj]
  refine ⟨labelContact a m,a.paid _ (labelContact a m),rfl,?_,?_⟩
  · intro x mx hit
    exact missed ann m (List.mem_append_right _ mx) ((flags.same x).mpr hit)
  intro q mq
  have col:=away q.col (List.mem_append_left _ (List.mem_map_of_mem mq))
  have row:=away q.row (List.mem_append_right _ (List.mem_map_of_mem mq))
  exact ⟨row.trans col.symm,by rw [row];decide⟩

theorem Harvest.Contact.keepRow (a : h.Contact sc u) (m : k∈h.board.old)
    (mi : h.ledger.sets k i=true) (row : i∈h.board.beforeRows) :
    i∈h.board.H++h.board.D := by
  have no := (sharedSiteContact a m mi).2
  rcases List.mem_append.mp row with mb|mu
  · exact List.mem_append_left _
      ((List.mem_append.mp (a.annotation.plan.labels.old.mem_iff.mp mb)).resolve_right
        (fun x=>no (List.mem_append_left _ (List.mem_append_left _ x))))
  exact List.mem_append_right _ ((List.mem_append.mp mu).resolve_right
    (fun x=>no (List.mem_append_left _ (List.mem_append_right _ x))))

theorem Harvest.Contact.afterCol (a : h.Contact sc u) (m : k∈h.board.old)
    (mi : h.ledger.sets k i=true) (col : i∈h.board.beforeCols) : i∈h.board.cols := by
  have no := (sharedSiteContact a m mi).2
  rcases List.mem_append.mp col with b|b
  · have yes := a.annotation.plan.labels.live.mem_iff.mpr (List.mem_append_right _ b)
    have old : i∉h.board.B := fun m=>a.annotation.plan.labels.sep _ (List.mem_append_left _ b)
      (List.mem_append_left _ (List.mem_append_left _ m))
    exact List.mem_append_left _ ((List.mem_append.mp yes).resolve_left
      (fun m=>old ((basisSame a.annotation no).mp m)))
  exact List.mem_append_right _ (List.mem_append_left _ ((List.mem_append.mp b).resolve_right
    (fun m=>no (List.mem_append_right _ (List.mem_append_right _ m)))))

theorem Harvest.Contact.oldAxis (a : h.Contact sc u) (m : k∈h.board.old)
    (mi : h.ledger.sets k i=true) : i∈h.board.beforeRows++h.board.beforeCols :=
  ((decks h).1.append (decks h).2).subset
    (a.phase.base.escrow.loc.scope _ (labelContact a m) _ mi)

theorem Harvest.Contact.faces (a : h.Contact sc u) (m : k∈h.board.old)
    (mi : h.ledger.sets k i=true) (mj : h.ledger.sets k j=true)
    (hit : h.board.table i j ≠0 ∨ h.board.M i j ≠0) :
    i∈h.board.H++h.board.D ∧ j∈h.board.beforeCols ∧ j∈h.board.cols := by
  rcases hit with newer|earlier
  · obtain ⟨r,c⟩:=a.capital.support _ _ newer
    have row := (List.mem_append.mp (a.oldAxis m mi)).resolve_right
      (fun left=>a.annotation.plan.post i (a.afterCol m mi left) (List.mem_append_left _ r))
    refine ⟨a.keepRow m mi row,?_,c⟩
    refine (List.mem_append.mp (a.oldAxis m mj)).resolve_left (fun left=>?_)
    have now : j∈h.board.rows := by
      rcases List.mem_append.mp (a.keepRow m mj left) with b|d
      · exact List.mem_append_left _ (a.annotation.plan.labels.new.mem_iff.mpr
          (List.mem_append_left _ b))
      exact List.mem_append_right _ (List.mem_append_left _ d)
    exact a.annotation.plan.post j c (List.mem_append_left _ now)
  obtain ⟨r,c⟩:=a.phase.base.armed.ready.live.sparse.2 i j earlier
  have before := (decks h).2.mem_iff.mp c
  exact ⟨a.keepRow m mi ((decks h).1.mem_iff.mp r),before,a.afterCol m mj before⟩

theorem Harvest.Contact.cell (a : h.Contact sc u) (p : Folios sc u h.front h.ledger routes)
    (both : Double h.front.desk.shelf h.ledger) (m : k∈h.board.old)
    (mi : h.ledger.sets k i=true) (mj : h.ledger.sets k j=true)
    (tight : sep h.ledger.sets h.ledger.q h.ledger.cs i j=h.ledger.p i+h.ledger.p j) :
    (post h routes).M i j=h.front.desk.shelf.M i j := by
  have key := labelContact a m
  have keep := a.untouchedInner (routes:=routes) m
  rw [keep.inside i j (by rw [sameMaskContact a m];exact mi)
    (by rw [sameMaskContact a m];exact mj)]
  change h.board.table i j=h.board.M i j
  by_cases hit : h.board.table i j≠0 ∨ h.board.M i j≠0
  · obtain ⟨row,col,newcol⟩:=a.faces m mi mj hit
    have eq : sep a.annotation.d.S a.annotation.d.q a.annotation.d.cs i j=
        a.annotation.d.h i+a.annotation.d.h j := by
      rw [a.annotation.S,a.annotation.q,a.annotation.cs,a.annotation.price]
      exact (h.ledger.zonesSep (a:=h.front.desk) (a.phase.base.escrow.loc.scope _ key _ mi)
        (a.phase.base.escrow.loc.scope _ key _ mj)).trans tight
    obtain ⟨_,f,mat,only,sch,free,I,_,upd,prod,_,_,valid,legal,_⟩:=a.after
    rw [a.annotation.table only prod]
    exact ParityShieldRound.restored a.annotation.d a.annotation.plan only sch free
      (prod _) upd (a.guard p both) mat row col newcol (a.interiorCut m mi mj) valid legal eq
  grind only

#print axioms Harvest.Contact.untouchedInner
#print axioms Harvest.Contact.interiorCut
#print axioms Harvest.Contact.keepRow
#print axioms Harvest.Contact.afterCol
#print axioms Harvest.Contact.oldAxis
#print axioms Harvest.Contact.faces
#print axioms Harvest.Contact.cell
end PortChart.Exit
