import PortChartPositionSearch

/-! Direct children of a just-born cut are exactly the old public
marked blocks fused by that same event. The old mark does not name a
real endpoint, so the unmarked old blocks give exactly the plain
real pairs in the newborn cut. -/
namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ForestLine.Executable Heritage
open ParityConnectGate (Below)
open PortController (grand)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3900000
set_option maxRecDepth 6500

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {c : Cutout} {t b r j l D d i : Nat}

theorem retainedBud (mj : j∈w.cs) :
    bud (w.folder s.desk c t b) j=bud w j := by
  unfold bud
  rw [(folderOld (a:=s.desk) (c:=c) (t:=t) (b:=b) mj).1,
    (folderOld (a:=s.desk) (c:=c) (t:=t) (b:=b) mj).2]

theorem markTop (base : OpenPhase sc u s w) (mb : s.mark D=some d) :
    ∃ j∈w.cs,bud w j=d ∧ s.desk.s.g.block (tip w j)=D ∧
      ∀i∈s.desk.shelf.axes,w.sets j i=true↔s.desk.s.g.block i=D ∧ i≠d := by
  let net := base.base.escrow.toNetwork
  obtain ⟨j,mj,endpt,mask⟩ := base.base.ports.top D d mb
  have inlet := (net.marks _ _ mb).2.2 _ mj
  have ne := (net.own j mj j mj).mpr rfl
  have budEq : bud w j=d := by
    unfold bud
    rcases endpt with h|h
    · rw [←h,inlet,ite_eq_right Bool.false_ne_true]
    have yes : w.sets j (w.link j).1=true := by
      rw [h] at inlet
      by_cases hh : w.sets j (w.link j).1=true
      · exact hh
      exact False.elim (ne ((Bool.eq_false_iff.mpr hh).trans inlet.symm))
    rw [yes,ite_eq_left rfl,h]
  exact ⟨j,mj,budEq,((mask _ (net.tipData mj).1).mp (net.tipData mj).2).1,mask⟩

theorem inMarkTop (base : OpenPhase sc u s w) (mj : j∈w.cs) (mb : s.mark D=some d)
    (eq : s.desk.s.g.block (tip w j)=D)
    (mask : ∀i∈s.desk.shelf.axes,w.sets l i=true↔s.desk.s.g.block i=D ∧ i≠d) :
    Below w.sets j l := by
  let net := base.base.escrow.toNetwork
  intro i hi
  refine (mask _ (net.loc.scope _ mj _ hi)).mpr
    ⟨(net.loc.block _ mj _ _ hi (net.tipData mj).2).trans eq,?_⟩
  exact fun e=>Bool.false_ne_true (((net.marks _ _ mb).2.2 _ mj).symm.trans (e ▸ hi))

theorem bornBelow (base : OpenPhase sc u s w) (fresh : s.desk.shelf.Fresh (s.desk.tag c t b))
    (stem : s.desk.s.before c=some r) (mj : j∈w.cs) :
    let v := w.folder s.desk c t b
    Below v.sets j (Desk.spare w.cs) ↔ s.desk.s.g.block (tip w j)∈c.keys s.desk.s.g.block := by
  let v := w.folder s.desk c t b
  let net := base.base.escrow.toNetwork
  have mask := (bornData (w:=w) fresh stem).1
  have old := (folderOld (a:=s.desk) (c:=c) (t:=t) (b:=b) mj).1
  constructor
  · intro h
    have inside := h (tip w j) (old.symm ▸ (net.tipData mj).2)
    rw [mask] at inside
    exact (_root_.of_decide_eq_true inside).resolve_left ((Shelf.freed fresh (net.tipData mj).1).1) |>.2
  intro joined i hi
  rw [old] at hi
  rw [mask]
  exact decide_eq_true (.inr ⟨net.loc.scope _ mj _ hi,
    (net.loc.block _ mj _ _ hi (net.tipData mj).2).symm ▸ joined⟩)

theorem bornChild (base : OpenPhase sc u s w) (cab : Cabinet s w)
    (fresh : s.desk.shelf.Fresh (s.desk.tag c t b)) (stem : s.desk.s.before c=some r) :
    let v := w.folder s.desk c t b
    Child v j (Desk.spare w.cs) ↔
      j∈w.cs ∧ ∃D∈c.keys s.desk.s.g.block, s.mark D=some (bud w j) := by
  let v := w.folder s.desk c t b
  let k := Desk.spare w.cs
  let net := base.base.escrow.toNetwork
  have docket : Docket w := ⟨cab.top,net.unique,net.own,base.base.escrow.due⟩
  have read (l : Nat) (ml : l∈w.cs) : v.sets l=w.sets l := (folderOld ml).1
  have cs : v.cs=k::w.cs := by simp [v,k,Books.folder,stem,Books.attach]
  have diff (l : Nat) (ml : l∈w.cs) : l≠k := fun h=>Nat.lt_irrefl _ (h ▸ Desk.spareGt ml)
  change Child v j k ↔ _
  constructor
  · intro child
    have m : j∈v.cs := child.key
    rw [cs] at m
    have mj := (List.mem_cons.mp m).resolve_left child.ne
    have on := (bornBelow base fresh stem mj).mp child.below
    obtain ⟨d,mb⟩ := base.base.ports.cover _ mj
    have same := net.atKey mj (net.tipData mj).2
    rw [same] at mb
    obtain ⟨l,ml,budEq,eq,mask⟩ := markTop base mb
    have jBelow := inMarkTop base mj mb rfl mask
    have vBelow : Below v.sets j l := by
      intro i
      rw [read j mj,read l ml]
      exact jBelow i
    have lBorn : Below v.sets l k := (bornBelow base fresh stem ml).mpr (eq.symm ▸ on)
    have E := (child.direct l (cs.symm ▸ List.mem_cons_of_mem _ ml) vBelow lBorn).resolve_right (diff l ml)
    subst l
    exact ⟨mj,_,on,budEq.symm ▸ mb⟩
  rintro ⟨mj,D,joined,mb⟩
  obtain ⟨h,mh,budEq,key,mask⟩ := markTop base mb
  have dj : s.desk.s.g.block (tip w j)=D := by
    have eq : s.desk.s.g.block (tip w j)=s.desk.s.g.block (bud w j) := by
      have h := net.inner j mj
      unfold tip bud
      split <;> grind
    exact eq.trans (net.marks _ _ mb).2.1
  have hj : h=j := by
    apply (net.own h mh j mj).mp
    have no := (net.marks _ _ mb).2.2 h mh
    have yes := (inMarkTop base mj mb dj mask) _ (net.tipData mj).2
    unfold Books.tip at yes
    unfold bud at no
    by_cases e : w.sets j (w.link j).1=true
    · rw [ite_eq_left e] at yes no
      exact fun clash=>Bool.false_ne_true (no.symm.trans (clash.symm.trans yes))
    rw [ite_eq_right e] at yes no
    exact fun clash=>Bool.false_ne_true (no.symm.trans (clash.trans yes))
  subst h
  refine ⟨cs.symm ▸ List.mem_cons_of_mem _ mj,diff j mj,(bornBelow base fresh stem mj).mpr (dj.symm ▸ joined),?_⟩
  intro l ml jl lk
  rw [cs] at ml
  rcases List.mem_cons.mp ml with e|nl
  · exact .inr e
  have jBelow : Below w.sets j l := by
    intro i
    rw [←read j mj,←read l nl]
    exact jl i
  have same := net.loc.block _ nl _ _ (jBelow _ (net.tipData mj).2) (net.tipData nl).2
  have lBelow := inMarkTop base nl mb (same.symm.trans dj) mask
  exact .inl (Order.antisymmetric cab.top.order (List.mem_reverse.mpr nl) (List.mem_reverse.mpr mj) lBelow jBelow)

theorem realNotMarked (base : OpenPhase sc u s w) (mb : s.mark D=some d)
    (real : i∈ends (graph u)) : i≠d := by
  obtain ⟨j,mj,eq,_,_⟩ := markTop base mb
  let net := base.base.escrow.toNetwork
  let grounded := base.base.armed.ready.table
  have m : w.link j∈w.ds := List.mem_map_of_mem mj
  have both : (w.link j).1∈ends w.ds ∧ (w.link j).2∈ends w.ds := by
    obtain ⟨before,after,e⟩ := List.append_of_mem m
    rw [e,ParityLayout.ends_append,ParityBud.ends]
    exact ⟨List.mem_append_right _ List.mem_cons_self,
      List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have need : bud w j∈ends w.ds := by
    unfold bud
    split
    · exact both.2
    exact both.1
  have distinct := (List.nodup_append.mp (grounded.distinct net.layout)).2.2
  exact fun e=>distinct _ real _ need (e.trans eq.symm)

theorem bornPlain (base : OpenPhase sc u s w) (cab : Cabinet s w)
    (fresh : s.desk.shelf.Fresh (s.desk.tag c t b)) (stem : s.desk.s.before c=some r) :
    let v := w.folder s.desk c t b
    let k := Desk.spare w.cs
    Plain u v k l ↔ Ground u v k l ∧ s.mark (s.desk.s.g.block (2*l))=none := by
  let v := w.folder s.desk c t b
  let k := Desk.spare w.cs
  let net := base.base.escrow.toNetwork
  change Plain u v k l ↔ _
  constructor
  · rintro ⟨gr,plain⟩
    refine ⟨gr,?_⟩
    cases mb : s.mark (s.desk.s.g.block (2*l)) with
    | none => rfl
    | some d =>
      have axis := Desk.realAxis (base.base.armed.ready.table.part.subset gr.1)
      have q := (bornData (w:=w) fresh stem).1
      have inBorn := gr.2
      rw [q] at inBorn
      rcases _root_.of_decide_eq_true inBorn with e|⟨_,inBlock⟩
      · exact False.elim ((Shelf.freed fresh axis).1 e)
      obtain ⟨j,mj,budEq,eq,mask⟩ := markTop base mb
      have ch : Child v j k :=
        (bornChild base cab fresh stem).mpr ⟨mj,_,inBlock,budEq.symm ▸ mb⟩
      have inside := (mask _ axis).mpr ⟨rfl,realNotMarked base mb gr.1⟩
      exact False.elim (Bool.false_ne_true ((plain j ch).symm.trans
        ((folderOld (a:=s.desk) (c:=c) (t:=t) (b:=b) mj).1.symm ▸ inside)))
  rintro ⟨gr,none⟩
  refine ⟨gr,fun j ch=>Bool.eq_false_iff.mpr ?_⟩
  intro inside
  obtain ⟨mj,D,inArea,mb⟩ := (bornChild base cab fresh stem).mp ch
  have bkey := net.atKey mj ((folderOld (a:=s.desk) (c:=c) (t:=t) (b:=b) mj).1 ▸ inside)
  have eq : s.desk.s.g.block (w.link j).1=D := by
    have h := (net.marks _ _ mb).2.1
    have same := net.inner j mj
    unfold bud at h
    split at h <;> grind
  rw [←bkey,eq,mb] at none
  contradiction

#print axioms bornChild
#print axioms bornPlain
end PortChart.Exit.Reopen.Gauge
