import PortChartContactGuard
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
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



open PortPivot ParityLayout ParityBridge PortController

theorem Reopen.Gauge.Local.autonomous (q : Reopen.Gauge.Local sc u s.desk.shelf.B w routes k)
    (hi : i∈routes k) (hj : j∈routes k) (eq : (H w i).aux=(H w j).aux) : i=j := by
  obtain ⟨n,live,_,rate⟩ := q.node
  have li := (live _).mpr hi
  have lj := (live _).mpr hj
  have fi := n.good _ li
  have fj := n.good _ lj
  have e : ParityRoute.code (n.tag i) (List.range (grand u))=
      ParityRoute.code (n.tag j) (List.range (grand u)) := by
    apply ParityPriceDigits.inject sc
    rw [←rate _ li,←rate _ lj]
    change ((H w i).aux - _)+((H w i).aux - _) = ((H w j).aux - _)+((H w j).aux - _)
    rw [eq]
  apply n.sep i j li lj
  intro d
  by_cases b : d∈List.range (grand u)
  · have := ParityRoute.recover fi.small fj.small fi.small fi.small _ (by rw [e]) d b
    omega
  · have zi : n.tag i d=0 := Classical.byContradiction (fun ne=>b (fi.used d ne).2.1)
    have zj : n.tag j d=0 := Classical.byContradiction (fun ne=>b (fj.used d ne).2.1)
    exact zi.trans zj.symm

namespace Harvest.Contact
variable (a : h.Contact sc u) (busy : h.Busy u)
  (p : Folios sc u h.front h.ledger routes)
  (mk : k∈h.board.new) (cx : h.crossSite k x)
  (mi : h.ledger.sets k i=true) (off : h.ledger.sets k j=false)
  (hit : (h.ledger.wires h.front.desk).edge i j)

include a
theorem oldOrder (m : k∈h.ledger.cs) (n : l∈h.ledger.cs)
    (cross : h.crossSite l x) (on : h.ledger.sets k x=true) :
    Below h.ledger.sets k l ∨ Below h.ledger.sets l k := by
  rcases a.cards.shape.lam k m l n with kl|lk|apart
  · exact .inl kl
  · exact .inr lk
  exact False.elim (Bool.false_ne_true ((apart x on).symm.trans cross.2.1))

theorem sameOld (mk : k∈h.board.new) (cross : h.crossSite l x)
    (on : h.ledger.sets k x=true) (away : h.ledger.sets k (h.board.matching x)=false)
    (cy : h.crossSite k y) : x=y := by
  obtain ⟨z,_,unique⟩ := a.crossing mk
  exact (unique x ⟨cross.1,on,away⟩).trans (unique y cy).symm

include busy p mk cx
theorem exposedTerminal :
    x∈routes k ∧ (H h.ledger x-Reopen.Gauge.start h.ledger k).aux≠0 := by
  obtain ⟨y,cr,_,ex,_⟩ := OldCross.oldCrossAnchorContact a busy mk
  obtain ⟨_,_,only⟩ := a.crossing mk
  have same := (only _ cr).trans (only _ cx).symm
  subst y
  have held := p.stored _ (a.visitedFee mk).1
  have mx := held.2 x cx.2.1 ex
  obtain ⟨n,live,norm,rate⟩ := held.1.node
  have inN := (live _).mpr mx
  exact ⟨mx,PortChartRebase.nonzero (norm _ inN) (rate _ inN)⟩

include mi off hit
theorem oldContactAux (eq : (H h.ledger i).aux=(H h.ledger x).aux) : i=x := by
  have m := (a.visitedFee mk).1
  have held := p.stored _ m
  have ⟨visible,nonzero⟩ := a.exposedTerminal busy p mk cx
  by_cases atBud : j=bud h.ledger k
  · subst j
    have zero := (Docket.originalContact a).noBud m mi hit.2
    apply False.elim
    apply nonzero
    have ident : (H h.ledger x-Reopen.Gauge.start h.ledger k).aux=
        (H h.ledger i-Reopen.Gauge.start h.ledger k).aux := by
      change (H h.ledger x).aux-_=(H h.ledger i).aux-_
      rw [eq]
    rw [ident,zero]
    rfl
  have face : exposed h.front.desk.shelf h.ledger k i :=
    ⟨j,by simp [cabin,off,atBud],hit.1⟩
  exact held.1.autonomous (s:=h.front) (held.2 i mi face) visible eq

theorem oldContactOnly (eq : H h.ledger i=H h.ledger x) : i=x :=
  a.oldContactAux busy p mk cx mi off hit (congrArg Lex.aux eq)

#print axioms oldOrder
#print axioms sameOld
#print axioms oldContactAux
end Harvest.Contact


#print axioms Harvest.Contact.oldContactOnly
end PortChart.Exit
