import PortChartStrung
import PortChartPositionSearch
import PortChartGaugeNames

namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ParityBud ParityBR ParityRoute ForestChain
  ParityShieldPort ParityConnectGate ParityPeelPass ParityLayout
  ForestLine.Executable PortChart.Street Heritage
open Spine (depths)
open PortController (grand)
open ForestLine (coeff)
open ParityPriceRead (Enc)
variable {F P : Type} [IntModule P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {k i j l x y m n r : Nat} {β d : Bool} {t b : Nat} {f : Cutout} {g : Tray F}
  {routes : Nat→List Nat} {B : List Nat} {c : Wheel}


variable {z : Disc} [LE P] {sc : Scalars P}
open ParityPriceRead (Enc)
open ParityRoute (code)
open PortChartRebase (Thin)

variable [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4500
open Spool

theorem depthOff (q : Nat→Lex P) (S : Nat→Nat→Bool) (cs : List Nat)
    (off : ∀j∈cs,S j x=false) :
    depth S q cs x=0 := by
  induction cs with
  | nil => rfl
  | cons i cs ih =>
    rw [depth,off i List.mem_cons_self,ite_eq_right Bool.false_ne_true,
      ih (fun _ m=>off _ (List.mem_cons_of_mem i m))]
    grind

theorem bornScope (base : OpenPhase sc u s w) (corr : Corresponds u s.desk)
    (fr : s.desk.shelf.Fresh (s.desk.tag f t b)) (stem : s.desk.s.before f=some r) (l : Nat) :
    Ground u (w.folder s.desk f t b) (Desk.spare w.cs) l ↔
      l∈s.desk.s.ls ∧ s.desk.s.owner l∈f.keys s.desk.s.g.block := by
  rw [corr.labels,Ground,(bornData (w:=w) fr stem).1,area,decide_eq_true_eq]
  constructor
  · rintro ⟨on,inside⟩
    have m : l∈List.range (grand u) := by
      have := realBound base.even on
      rw [List.mem_range]
      omega
    have axis : 2*l∈s.desk.shelf.axes := Desk.realAxis (base.base.armed.ready.table.part.subset on)
    rw [corr.owner l m]
    exact ⟨m,(inside.resolve_left (Shelf.freed fr axis).1).2⟩
  rintro ⟨m,inK⟩
  have on := groundLine base.even m
  rw [corr.owner l m] at inK
  exact ⟨on,.inr ⟨Desk.realAxis (base.base.armed.ready.table.part.subset on),inK⟩⟩

theorem bornTip (fr : s.desk.shelf.Fresh (s.desk.tag f t b)) (stem : s.desk.s.before f=some r) :
    tip (w.folder s.desk f t b) (Desk.spare w.cs)=t := by
  have lk : (w.folder s.desk f t b).link (Desk.spare w.cs)=joint s.desk t b r :=
    by simp [Books.folder,stem,Books.attach]
  unfold tip
  rw [(bornData (w:=w) fr stem).1,lk]
  by_cases hr : r∈s.desk.shelf.rows
  · simp [joint,hr,atTip]
  simp [joint,hr,atBud fr]

theorem bornLabel (stem : s.desk.s.before f=some r) :
    Desk.spare w.cs∈(w.folder s.desk f t b).cs := by
  simp [Books.folder,stem,Books.attach]

theorem priorAtKey (base : OpenPhase sc u s w)
    (fork : Fork base.base.armed.ready.live.family x y f)
    (stem : s.desk.s.before f=some r) (m : i∈f.keys s.desk.s.g.block) :
    ∃j p,s.desk.s.g.role j=.plus ∧ s.desk.s.g.block j=i ∧ s.desk.s.prev i=some p := by
  obtain ⟨j,a,b⟩ := fork.points m
  have ne : s.desk.s.prev i≠none := by
    intro z
    have q : s.desk.s.before f=none := (fork.chamber m z).2.2
    rw [stem] at q
    contradiction
  obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp ne
  exact ⟨j,p,a,b,hp⟩

theorem bornGate (base : OpenPhase sc u s w)
    (fork : Fork base.base.armed.ready.live.family x y f)
    (fr : s.desk.shelf.Fresh (s.desk.tag f t b)) (stem : s.desk.s.before f=some r)
    (m : i∈f.keys s.desk.s.g.block) :
    let v := w.folder s.desk f t b
    let g := s.desk.s.gate i
    v.p g=s.desk.s.g.h g ∧ depths v g=0 := by
  obtain ⟨j,p,sj,rfl,pr⟩ := priorAtKey base fork stem m
  let g := s.desk.s.gate (s.desk.s.g.block j)
  let v := w.folder s.desk f t b
  have a := (base.base.armed.ready.live.book.entrance sj pr).1
  have axis := base.base.armed.ready.live.bound _ a
  have e : depths v g=0 := by
    rw [folderDepth]
    exact depthOff w.q w.sets w.cs (fun _ n=>base.base.gateOutside base.forward sj pr n)
  have cost : H v g=s.desk.s.g.h g :=
    (Stack.oldHeight w fr axis).trans (base.base.escrow.ledger.prices _ a).symm
  change v.p g-depths v g=_ at cost
  rw [e] at cost
  exact ⟨by change v.p g=_;grind only,e⟩

theorem bornApex (base : OpenPhase sc u s w) (cab : Cabinet s w)
    (fork : Fork base.base.armed.ready.live.family x y f)
    (fr : s.desk.shelf.Fresh (s.desk.tag f t b)) (stem : s.desk.s.before f=some r) :
    let v := w.folder s.desk f t b
    let top := tip v (Desk.spare w.cs)
    v.p top=s.desk.s.g.h r ∧ depths v top=0 := by
  let v := w.folder s.desk f t b
  let top := tip v (Desk.spare w.cs)
  have dock := Stack.newDocket base fork fr cab
  have cost : H v top=s.desk.s.g.h r := by
    rw [show H v top=_ from dock.fromTip (bornLabel stem),Stack.newAnchor base fork fr stem,
      stem,Book.input]
  have flat : depths v top=0 := by
    rw [show top=t from bornTip fr stem,folderDepth]
    exact depthOff w.q w.sets w.cs (fun j m=>Bool.eq_false_iff.mpr
      (fun e=>fr.1 (base.base.escrow.loc.scope j m _ e)))
  change v.p top-depths v top=_ at cost
  rw [flat] at cost
  exact ⟨by change v.p top=_;grind only,flat⟩

#print axioms depthOff
#print axioms bornScope
#print axioms bornTip
#print axioms bornLabel
#print axioms priorAtKey
#print axioms bornGate
#print axioms bornApex
end PortChart.Exit.Reopen.Gauge
