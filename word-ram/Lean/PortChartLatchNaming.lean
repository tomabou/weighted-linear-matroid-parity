import PortChartSignedFolios
import BoardLatch

/-! PortChartGaugeSignedChildren specialized to the weaker corner predicate. This is the state immediately after a release, before a full LiveState may exist. -/
namespace PortChart.Exit.Reopen.Gauge.Latch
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

theorem markTop (base : Turnstile sc u s w) (mb : s.mark D=some d) :
    ∃ j∈w.cs,bud w j=d ∧ s.desk.s.g.block (tip w j)=D ∧
      ∀i∈s.desk.shelf.axes,w.sets j i=true↔s.desk.s.g.block i=D ∧ i≠d := by
  let net := base.escrow.toNetwork
  obtain ⟨j,mj,endpt,mask⟩ := base.ports.top D d mb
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

theorem inMarkTop (base : Turnstile sc u s w) (mj : j∈w.cs) (mb : s.mark D=some d)
    (eq : s.desk.s.g.block (tip w j)=D)
    (mask : ∀i∈s.desk.shelf.axes,w.sets l i=true↔s.desk.s.g.block i=D ∧ i≠d) :
    Below w.sets j l := by
  let net := base.escrow.toNetwork
  intro i hi
  refine (mask _ (net.loc.scope _ mj _ hi)).mpr
    ⟨(net.loc.block _ mj _ _ hi (net.tipData mj).2).trans eq,?_⟩
  exact fun e=>Bool.false_ne_true (((net.marks _ _ mb).2.2 _ mj).symm.trans (e ▸ hi))

theorem bornBelow (base : Turnstile sc u s w) (fresh : s.desk.shelf.Fresh (s.desk.tag c t b))
    (stem : s.desk.s.before c=some r) (mj : j∈w.cs) :
    let v := w.folder s.desk c t b
    Below v.sets j (Desk.spare w.cs) ↔ s.desk.s.g.block (tip w j)∈c.keys s.desk.s.g.block := by
  let v := w.folder s.desk c t b
  let net := base.escrow.toNetwork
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

theorem bornChild (base : Turnstile sc u s w) (cab : Cabinet s w)
    (fresh : s.desk.shelf.Fresh (s.desk.tag c t b)) (stem : s.desk.s.before c=some r) :
    let v := w.folder s.desk c t b
    Child v j (Desk.spare w.cs) ↔
      j∈w.cs ∧ ∃D∈c.keys s.desk.s.g.block, s.mark D=some (bud w j) := by
  let v := w.folder s.desk c t b
  let k := Desk.spare w.cs
  let net := base.escrow.toNetwork
  have docket : Docket w := ⟨cab.top,net.unique,net.own,base.escrow.due⟩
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
    obtain ⟨d,mb⟩ := base.ports.cover _ mj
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

theorem realNotMarked (base : Turnstile sc u s w) (mb : s.mark D=some d)
    (real : i∈ends (graph u)) : i≠d := by
  obtain ⟨j,mj,eq,_,_⟩ := markTop base mb
  let net := base.escrow.toNetwork
  let grounded := base.table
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

theorem bornPlain (base : Turnstile sc u s w) (cab : Cabinet s w)
    (fresh : s.desk.shelf.Fresh (s.desk.tag c t b)) (stem : s.desk.s.before c=some r) :
    let v := w.folder s.desk c t b
    let k := Desk.spare w.cs
    Plain u v k l ↔ Ground u v k l ∧ s.mark (s.desk.s.g.block (2*l))=none := by
  let v := w.folder s.desk c t b
  let k := Desk.spare w.cs
  let net := base.escrow.toNetwork
  change Plain u v k l ↔ _
  constructor
  · rintro ⟨gr,plain⟩
    refine ⟨gr,?_⟩
    cases mb : s.mark (s.desk.s.g.block (2*l)) with
    | none => rfl
    | some d =>
      have axis := Desk.realAxis (base.table.part.subset gr.1)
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
end PortChart.Exit.Reopen.Gauge.Latch


namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

open Heritage (Child)
namespace Names.LatchCore
variable {D : Nat}
variable (base : Turnstile sc u s w)
include base

theorem distinct (m : k∈w.cs) (n : l∈w.cs) (eq : bud w k=bud w l) : k=l := by
  let g := s.desk.shelf
  have lay := base.escrow.layout
  have nd := (grouping g.B g.N g.D g.E).nodup_iff.mp base.table.sparse.1
  obtain ⟨rd,cd,ne⟩ := List.nodup_append.mp (List.nodup_append.mp nd).2.1
  have ends (j : Nat) (mj : j∈w.cs) : (w.link j).1∈g.D ∧ (w.link j).2∈g.E := by
    have l : w.link j∈w.ds := List.mem_map_of_mem mj
    change g.Layout w.ds at lay
    rw [lay.1,lay.2]
    exact ⟨List.mem_map_of_mem l,List.mem_map_of_mem l⟩
  have rm := ends k m
  have rn := ends l n
  change g.Layout w.ds at lay
  rw [lay.1,dr,Books.ds,List.map_map] at rd
  rw [lay.2,dc,Books.ds,List.map_map] at cd
  unfold bud at eq
  split at eq <;> split at eq
  · exact injection cd m n eq
  · exact False.elim (ne _ rn.1 _ rm.2 eq.symm)
  · exact False.elim (ne _ rm.1 _ rn.2 eq)
  exact injection rd m n eq

theorem found (m : j∈w.cs) : key w (bud w j)=j := by
  unfold key
  cases e : w.cs.find? (fun i=>decide (bud w i=bud w j)) with
  | none =>
    have no := List.find?_eq_none.mp e j m
    exact False.elim (no (decide_eq_true rfl))
  | some i =>
    have hit := List.find?_some e
    exact distinct base (List.mem_of_find?_eq_some e) m (_root_.of_decide_eq_true hit)


variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable (even : u.m%2=0)
    (fork : Fork base.corner.family x y c)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) (stem : s.desk.s.before c=some r)

include base fork stem
omit [DecidableEq P] in
theorem incoming (key : D∈c.keys s.desk.s.g.block) :
    ∃i q,s.desk.s.g.role i=.plus ∧ s.desk.s.g.block i=D ∧ s.desk.s.prev D=some q := by
  obtain ⟨i,send,same⟩ := fork.points key
  cases e : s.desk.s.prev D with
  | none =>
    have z : s.desk.s.before c=none := (fork.chamber key e).2.2
    exact False.elim (Option.some_ne_none _ (stem.symm.trans z))
  | some q => exact ⟨i,q,send,same,rfl⟩

omit [DecidableEq P] in
theorem gate (key : D∈c.keys s.desk.s.g.block) :
    s.desk.s.gate D∈s.desk.shelf.axes ∧ s.desk.s.g.block (s.desk.s.gate D)=D := by
  obtain ⟨i,q,send,e,prev⟩ := incoming base fork stem key
  subst D
  have v := base.corner
  have port := v.book.entrance send prev
  exact ⟨v.bound _ port.1,port.2⟩

include even
omit [DecidableEq P] in
theorem plainGate (key : D∈c.keys s.desk.s.g.block) (m : s.mark D=none) :
    ∀i∈s.desk.shelf.axes,s.desk.s.g.block i=D ↔ i/2=s.desk.s.gate D/2 := by
  obtain ⟨axis,same⟩ := gate base fork stem key
  obtain ⟨e,me,tiny⟩ := base.plain.tiny _ axis (same.symm ▸ m)
  obtain ⟨j,rfl⟩ := PortPivot.aligned even e me
  have atG := (tiny _ axis).mp rfl
  change s.desk.s.gate D=2*j ∨ s.desk.s.gate D=2*j+1 at atG
  intro i mi
  have t := tiny i mi
  rw [same] at t
  change _ ↔ i=2*j ∨ i=2*j+1 at t
  rw [t]
  omega

theorem back (key : D∈c.keys s.desk.s.g.block) :
    invert s w (name s w D)=D := by
  unfold name
  cases m : s.mark D with
  | some d =>
    obtain ⟨j,mj,eq,_,_⟩ := Latch.markTop base m
    subst d
    dsimp only
    rw [found base mj,invert,ite_eq_left (show (2*j+1)%2=1 by omega),show (2*j+1)/2=j by omega]
    exact (base.escrow.marks _ _ m).2.1
  | none =>
    have axis := (gate base fork stem key).1
    have same := (gate base fork stem key).2
    obtain ⟨e,me,tiny⟩ := base.plain.tiny _ axis (same.symm ▸ m)
    obtain ⟨j,rfl⟩ := PortPivot.aligned even e me
    have atG := (tiny _ axis).mp rfl
    change s.desk.s.gate D=2*j ∨ s.desk.s.gate D=2*j+1 at atG
    have h : s.desk.s.gate D/2=j := by omega
    have real := Desk.realAxis (base.table.part.subset (bothEnds me).1)
    dsimp only
    rw [h,invert,ite_eq_right (show (2*j)%2≠1 by omega),show 2*j/2=j by omega]
    exact ((tiny _ real).mpr (.inl rfl)).trans same


#print axioms plainGate
#print axioms back
end Names.LatchCore
namespace Names
namespace LatchCore
variable {D : Nat} 
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable (base : Turnstile sc u s w) (even : u.m%2=0)
    (fork : Fork base.corner.family x y c)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) (stem : s.desk.s.before c=some r)

variable (cab : Cabinet s w) (corr : Corresponds u s.desk)
include base even

omit [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem physical (real : 2*i∈ends (graph u)) :
    2*i∈s.desk.shelf.axes ∧ i∈List.range (grand u) := by
  refine ⟨Desk.realAxis (base.table.part.subset real),?_⟩
  rw [graph,PortController.fullLabels u even,←PortController.totalColumns u even,
    List.mem_range] at real
  rw [List.mem_range]
  omega

include fork fr stem cab corr

omit fork in
theorem marked (j : Nat)
    (cj : Child (w.folder s.desk c t b) j (Desk.spare w.cs)) :
    let v := w.folder s.desk c t b
    ∃D∈c.keys s.desk.s.g.block,
      name s w D=2*j+1 ∧ s.mark D=some (bud v j) ∧
      ∀ i,(Ground u v (Desk.spare w.cs) i ∧ s.desk.s.owner i=D)↔Ground u v j i := by
  obtain ⟨mj,D,on,flag⟩ := (Latch.bornChild base cab fr stem).mp cj
  obtain ⟨l,ml,eq,_,mask⟩ := Latch.markTop base flag
  have same := distinct base ml mj eq
  subst l
  refine ⟨D,on,?_,?_,?_⟩
  · simp only [name,flag,found base mj]
  · rw [retainedBud (s:=s) mj]
    exact flag
  intro i
  have read := (folderOld (a:=s.desk) (c:=c) (t:=t) (b:=b) mj).1
  constructor
  · rintro ⟨⟨real,_⟩,owner⟩
    obtain ⟨axis,m⟩ := physical base even real
    rw [corr.owner i m] at owner
    refine ⟨real,?_⟩
    rw [read]
    exact (mask _ axis).mpr ⟨owner,Latch.realNotMarked base flag real⟩
  rintro ⟨real,active⟩
  obtain ⟨axis,m⟩ := physical base even real
  refine ⟨⟨real,cj.below _ active⟩,?_⟩
  rw [read] at active
  exact (corr.owner _ m).trans ((mask _ axis).mp active).1

theorem plain (l : Nat)
    (cl : Plain u (w.folder s.desk c t b) (Desk.spare w.cs) l) :
    let v := w.folder s.desk c t b
    ∃D∈c.keys s.desk.s.g.block,
      name s w D=2*l ∧ s.mark D=none ∧ s.desk.s.gate D=point l (!(parity s l)) ∧
      ∀ i,(Ground u v (Desk.spare w.cs) i ∧ s.desk.s.owner i=D)↔i=l := by
  obtain ⟨gr,off⟩ := (Latch.bornPlain base cab fr stem).mp cl
  obtain ⟨axis,live⟩ := physical base even gr.1
  have active := gr.2
  rw [(bornData (w:=w) fr stem).1,area,decide_eq_true_eq] at active
  let D := s.desk.s.g.block (2*l)
  have joined : D∈c.keys s.desk.s.g.block :=
    (active.resolve_left ((ForestLine.Executable.Shelf.freed fr axis).1)).2
  have pair := plainGate base even fork stem joined off
  have num : s.desk.s.gate D/2=l := by
    have := (pair _ axis).mp rfl
    change 2*l/2=s.desk.s.gate D/2 at this
    omega
  refine ⟨D,joined,?_,off,?_,?_⟩
  · simp only [name,show s.mark D=none from off,num]
  · change s.desk.s.gate D=point l (!(decide (s.desk.s.gate D≠2*l)))
    by_cases e : s.desk.s.gate D=2*l
    · simp [e,point]
    have f : s.desk.s.gate D=2*l+1 := by omega
    simp [point,f]
  intro i
  constructor
  · rintro ⟨⟨real,_⟩,owner⟩
    obtain ⟨axisI,m⟩ := physical base even real
    rw [corr.owner i m] at owner
    have eq := (pair _ axisI).mp owner
    rw [num] at eq
    omega
  rintro rfl
  exact ⟨gr,corr.owner _ live⟩

end LatchCore
variable {D : Nat} 
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable (base : Turnstile sc u s w) (even : u.m%2=0)
    (fork : Fork base.corner.family x y c)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) (stem : s.desk.s.before c=some r)

variable (cab : Cabinet s w) (corr : Corresponds u s.desk)
include base even fork fr stem cab corr

def latchBuild : SignedNameMap u s (w.folder s.desk c t b) (Desk.spare w.cs) c where
  name := name s w
  invert := invert s w
  parity := parity s
  back := fun _ m=>LatchCore.back base even fork stem m
  marked := LatchCore.marked base even fr stem cab corr
  plain := LatchCore.plain base even fork fr stem cab corr

theorem existsLatchName : Nonempty (SignedNameMap u s (w.folder s.desk c t b) (Desk.spare w.cs) c) :=
  ⟨latchBuild base even fork fr stem cab corr⟩

#print axioms LatchCore.marked
#print axioms LatchCore.plain
#print axioms existsLatchName
end Names
end Gauge
end Reopen
end Exit
end PortChart
