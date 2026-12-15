import PortChartGaugeChild
import PortChartLocalCodes

/-! The direct-child address of an actual interior axis in a laminar
cut. Within one address and one face, equality of the old auxiliary
height identifies the physical axis. No route choice appears here. -/
namespace PortChart.Exit.Reopen.Gauge.Heritage
open Lean.Grind ParityCode ParityPrice ParityBud
open ForestLine.Executable
open ParityConnectGate (Below)
open ParityLayout (dr dc grouping)
open PortController (grand)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {g : Tray F} {w : Books P}
  {routes : Nat→List Nat} {k i j l x y : Nat} {b : Bool}

def Raw (g : Tray F) (w : Books P) (routes : Nat→List Nat) (k i : Nat) : Prop :=
  i∈g.axes ∧ w.sets k i=true ∧ i≠tip w k ∧ ∀ j,Child w j k → w.sets j i=true → i∈routes j

theorem eligibleRaw (r : Nat) : Eligible g w routes k r i ↔ Raw g w routes k i ∧ i≠r := by
  unfold Eligible Raw
  grind only

def Face (u : Input F P) (w : Books P) (k i j : Nat) (b : Bool) : Prop :=
  (∃ d, Child w d k ∧ j=2*d+1 ∧
    ((b=true ∧ w.sets d i=true) ∨ (b=false ∧ i=bud w d))) ∨
  (i∈ends (graph u) ∧ (∀ d,Child w d k → cabin w d i=false) ∧
    j=2*(i/2) ∧ b=decide (i%2=0))

theorem localHeight {d : Nat} (resident : Local sc u g.B w routes d)
    (iy : x∈routes d) (jy : y∈routes d) (eq : (H w x).aux=(H w y).aux) : x=y := by
  obtain ⟨n,live,fit,price⟩ := resident.node
  have lx := (live _).mpr iy
  have ly := (live _).mpr jy
  have fx := n.good _ lx
  have fy := n.good _ ly
  have code : ParityRoute.code (n.tag x) (List.range (grand u))=
      ParityRoute.code (n.tag y) (List.range (grand u)) := by
    apply ParityPriceDigits.inject sc
    rw [←price _ lx,←price _ ly]
    change ((H w x).aux - _)+((H w x).aux - _) = ((H w y).aux - _)+((H w y).aux - _)
    rw [eq]
  apply n.sep x y lx ly
  intro d
  by_cases on : d∈List.range (grand u)
  · have := ParityRoute.recover fx.small fy.small fx.small fx.small _ (by rw [code]) d on
    omega
  · have x0 : n.tag x d=0 := Classical.byContradiction (fun n=>on (fx.used d n).2.1)
    have y0 : n.tag y d=0 := Classical.byContradiction (fun n=>on (fy.used d n).2.1)
    exact x0.trans y0.symm

theorem sameFace
    (resident : ∀ d,Child w d k → Local sc u g.B w routes d)
    (rx : Raw g w routes k x) (ry : Raw g w routes k y)
    (fx : Face u w k x j b) (fy : Face u w k y j b)
    (height : (H w x).aux=(H w y).aux) : x=y := by
  rcases fx with h|⟨_,_,jx,bx⟩ <;> rcases fy with f|⟨_,_,jy,byy⟩
  · obtain ⟨c,hc,jc,casesX⟩ := h
    obtain ⟨d,hd,jd,casesY⟩ := f
    have eq : c=d := by omega
    subst d
    rcases casesX with x|x <;> rcases casesY with y|y
    · exact localHeight (resident c hc) (rx.2.2.2 c hc x.2) (ry.2.2.2 c hc y.2) height
    · exact False.elim (Bool.false_ne_true (y.1.symm.trans x.1))
    · exact False.elim (Bool.false_ne_true (x.1.symm.trans y.1))
    exact x.2.trans y.2.symm
  · obtain ⟨d,_,q,_⟩:=h;omega
  · obtain ⟨d,_,q,_⟩:=f;omega
  have div : x/2=y/2 := by omega
  have same := bx.symm.trans byy
  by_cases xp : x%2=0 <;> by_cases yp : y%2=0 <;> simp [xp,yp] at same <;> omega

theorem Child.enclosing (t : Topology w) (low : l∈w.cs) (ne : l≠k)
    (sub : Below w.sets l k) :
    ∃ d,Child w d k ∧ Below w.sets l d := by
  classical
  let p := fun j=>decide (j≠k ∧ Below w.sets l j ∧ Below w.sets j k)
  let ls := w.cs.reverse.filter p
  have m : l∈ls := List.mem_filter.mpr
    ⟨List.mem_reverse.mpr low,decide_eq_true ⟨ne,(fun _ h=>h),sub⟩⟩
  have nz : ls≠[] := by
    intro eq
    rw [eq] at m
    exact List.not_mem_nil m
  let d := ls.getLast nz
  have list : ls.dropLast++[d]=ls := List.dropLast_concat_getLast nz
  have md : d∈ls := List.getLast_mem nz
  obtain ⟨mem,hd⟩ := List.mem_filter.mp md
  obtain ⟨different,lower,upper⟩ := (of_decide_eq_true hd :
    d≠k ∧ Below w.sets l d ∧ Below w.sets d k)
  have po := t.order.filter p
  change ls.Pairwise (fun i j=>¬Below w.sets j i) at po
  rw [←list] at po
  refine ⟨d,⟨List.mem_reverse.mp mem,different,upper,?_⟩,lower⟩
  intro j mj mid top
  by_cases eq : j=k
  · exact .inr eq
  have jm : j∈ls := List.mem_filter.mpr
    ⟨List.mem_reverse.mpr mj,decide_eq_true ⟨eq,(fun _ h=>mid _ (lower _ h)),top⟩⟩
  rw [←list] at jm
  rcases List.mem_append.mp jm with isEarly|isLast
  · exact False.elim ((List.pairwise_append.mp po).2.2 j isEarly d List.mem_cons_self mid)
  exact .inl (List.mem_singleton.mp isLast)

theorem dummyCabin (v : Vault sc u g w) (axis : i∈g.axes) (notReal : i∉ends (graph u)) :
    ∃ d∈w.cs,(i=tip w d ∨ i=bud w d) := by
  have whole := (grouping g.B g.N g.D g.E).mem_iff.mp axis
  have dm : i∈g.D++g.E := (List.mem_append.mp whole).resolve_left
    (fun r=>notReal (v.grounded.part.mem_iff.mpr r))
  rcases List.mem_append.mp dm with r|c
  · rw [v.layout.1,dr,Books.ds,List.map_map] at r
    obtain ⟨d,m,e⟩ := List.mem_map.mp r
    refine ⟨d,m,?_⟩
    change (w.link d).1=i at e
    unfold tip bud
    split <;> first | exact .inl e.symm | exact .inr e.symm
  rw [v.layout.2,dc,Books.ds,List.map_map] at c
  obtain ⟨d,m,e⟩ := List.mem_map.mp c
  refine ⟨d,m,?_⟩
  change (w.link d).2=i at e
  unfold tip bud
  split <;> first | exact .inl e.symm | exact .inr e.symm

theorem rawFace (v : Vault sc u g w) (mk : k∈w.cs) (r : Raw g w routes k i) :
    ∃ j b, Face u w k i j b := by
  classical
  by_cases has : ∃ d,Child w d k ∧ cabin w d i=true
  · obtain ⟨d,m,c⟩ := has
    rcases cabin_iff.mp c with inner|bud
    · exact ⟨2*d+1,true,.inl ⟨d,m,rfl,.inl ⟨rfl,inner⟩⟩⟩
    exact ⟨2*d+1,false,.inl ⟨d,m,rfl,.inr ⟨rfl,bud⟩⟩⟩
  have no (d : Nat) (p : Child w d k) : cabin w d i=false :=
    Bool.eq_false_iff.mpr (fun n=>has ⟨d,p,n⟩)
  by_cases real : i∈ends (graph u)
  · exact ⟨2*(i/2),decide (i%2=0),.inr ⟨real,no,rfl,rfl⟩⟩
  obtain ⟨d,md,h⟩ := dummyCabin v r.1 real
  have tc : w.sets k (tip w d)=true := by
    rcases h with p|p
    · simpa [p] using r.2.1
    have ne : d≠k := by
      intro eq
      subst d
      exact Bool.false_ne_true ((exclusive v mk).1.symm.trans (p ▸ r.2.1))
    exact (shared v md mk ne).symm.trans (p ▸ r.2.1)
  have distinct : d≠k := by
    intro eq
    subst d
    rcases h with p|p
    · exact r.2.2.1 p
    exact Bool.false_ne_true ((exclusive v mk).1.symm.trans (p ▸ r.2.1))
  have contained : Below w.sets d k := by
    rcases v.top.lam _ md _ mk with lt|gt|away
    · exact lt
    · exact False.elim (Bool.false_ne_true ((exclusive v md).1.symm.trans
        (gt _ ((shared v md mk distinct).trans tc))))
    exact False.elim (Bool.false_ne_true ((away _ (exclusive v md).2).symm.trans tc))
  obtain ⟨a,ma,da⟩ := Child.enclosing v.top md distinct contained
  have inOwn : cabin w d i=true := by
    apply cabin_iff.mpr
    rcases h with h|h
    · exact .inl (h.symm ▸ (exclusive v md).2)
    exact .inr h
  have point : cabin w a i=true := by
    by_cases eq : d=a
    · exact eq ▸ inOwn
    exact cabin_iff.mpr (.inl (Reopen.inside v md ma.key eq da inOwn))
  exact (has ⟨a,ma,point⟩).elim

#print axioms sameFace
#print axioms Child.enclosing
#print axioms rawFace
end PortChart.Exit.Reopen.Gauge.Heritage
