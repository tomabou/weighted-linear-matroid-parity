import PortChartSpool

namespace PortChart.Street.Spool
open Lean.Grind ForestChain PortChartRebase ParityRoute ParityCode ParityPrice
  ForestLine.Executable ParityUnits ParitySenderTrack ParityGrowthFork
open ParityPriceRead (Enc)
variable {P : Type} [IntModule P] [LE P] {s : Book P} {sc : Scalars P}
  {u : Units s.g Nat} {c : Cutout} {x y i j k l m n r : Nat} {xs ys : List Nat}
  {h : s.Catalogue sc}

variable {ks : List Nat} {name inv : Nat→Nat} {A : Nat→Prop}
set_option linter.unusedSectionVars false

/-- Pad precisely the common two-exit unit into both arms. -/
def firstArm (c : Cutout) := if c.i=c.j then c.xs else c.i::c.xs
def secondArm (c : Cutout) := if c.i=c.j then c.ys else c.j::c.ys

structure Parallel (u : Units s.g Nat) (r x y : Nat) (xs ys ks : List Nat) : Prop where
  left : Way u r xs x
  right : Way u r ys y
  uses : ∀k,k∈ks ↔ k∈xs.map s.g.block ∨ k∈ys.map s.g.block
  joint : ∀k,k∈xs.map s.g.block → k∈ys.map s.g.block →
    ∃a b as bs,xs=a::as ∧ ys=b::bs ∧ a≠b ∧ s.g.block a=k ∧ s.g.block b=k

theorem arms (f : Fork u x y c) (m : c.parent s.g.block u.prev=some r) :
    Parallel u r x y (firstArm c) (secondArm c) (c.keys s.g.block) := by
  have nd := f.unique
  rw [List.map_append,List.map_reverse,List.nodup_append] at nd
  have sep (k : Nat) (l : k∈c.xs.map s.g.block) (z : k∈c.ys.map s.g.block) :=
    nd.2.2 _ l _ (List.mem_reverse.mpr z) rfl
  unfold firstArm secondArm Cutout.keys
  unfold Cutout.parent at m
  dsimp only
  by_cases e : c.i=c.j
  · rw [ite_eq_left e] at m
    obtain rfl := Option.some.inj m
    rw [ite_eq_left e,ite_eq_left e,ite_eq_left e]
    exact ⟨f.left,e.symm ▸ f.right,s.tail c,fun k l p=>False.elim (sep k l p)⟩
  rw [ite_eq_right e] at m
  rw [ite_eq_right e,ite_eq_right e,ite_eq_right e]
  refine ⟨.next (start f.left) m f.left,.next (start f.right) (by rw [←f.share];exact m) f.right,?_,?_⟩
  · intro k
    simp only [List.mem_cons,List.map_cons,List.map_append,List.map_reverse,List.mem_append,
      List.mem_reverse,f.share]
    grind only
  intro k l p
  have eq : k=s.g.block c.i := by
    rcases List.mem_cons.mp l with t|t
    · exact t
    rcases List.mem_cons.mp p with a|a
    · exact a.trans f.share.symm
    exact False.elim (sep k t a)
  exact ⟨c.i,c.j,_,_,rfl,rfl,e,eq.symm,f.share.symm.trans eq.symm⟩

theorem Parallel.low (a : Parallel u r x y xs ys ks)
    (l : k∈xs.map s.g.block) (p : k∈ys.map s.g.block) (m : j∈ks) (ne : j≠k) :
    u.depth k<u.depth j := by
  obtain ⟨i,b,is,bs,rfl,rfl,_,ib,bb⟩ := a.joint k l p
  rcases (a.uses j).mp m with q|q
  · cases a.left with
    | next _ _ tail =>
      rw [←ib]
      exact higherThan tail ((List.mem_cons.mp q).resolve_left (fun e=>ne (e.trans ib)))
  cases a.right with
  | next _ _ tail =>
    rw [←bb]
    exact higherThan tail ((List.mem_cons.mp q).resolve_left (fun e=>ne (e.trans bb)))

theorem Parallel.jointOdd (a : Parallel u r x y xs ys ks) (h : s.Catalogue sc)
    (prev : u.prev=s.prev) (l : k∈xs.map s.g.block) (p : k∈ys.map s.g.block) :
    ∃i,i∈s.ls ∧ s.owner i=k ∧ stream h xs i + stream h ys i = s.sign i ∧ s.sign i≠0 := by
  obtain ⟨j,b,js,bs,rfl,rfl,ne,jk,bk⟩ := a.joint k l p
  have ax := a.left
  have ay := a.right
  have sx := pointOn ax (List.mem_cons_self (a:=j))
  have sy := pointOn ay (List.mem_cons_self (a:=b))
  obtain ⟨i,diff⟩ := separate h sx sy (jk.trans bk.symm) ne
  have op : s.owner i=k := by
    apply Classical.byContradiction
    intro n
    exact diff ((blank h (fun eq=>n (eq.trans jk))).trans (blank h (fun eq=>n (eq.trans bk))).symm)
  have t := exactWord h ax List.mem_cons_self (op.trans jk.symm)
  have e := exactWord h ay List.mem_cons_self (op.trans bk.symm)
  have neq : stream h (j::js) i ≠ stream h (b::bs) i := by rwa [t,e]
  by_cases z : stream h (j::js) i=0
  · have nz : stream h (b::bs) i≠0 := fun q=>neq (z.trans q.symm)
    obtain ⟨_,u,v⟩ := streamLaw h prev ay nz
    exact ⟨i,u,op,by omega,by omega⟩
  obtain ⟨_,u,v⟩ := streamLaw h prev ax z
  have w : stream h (b::bs) i=0 := Classical.byContradiction
    (fun nz=>neq (v.trans (streamLaw h prev ay nz).2.2.symm))
  exact ⟨i,u,op,by omega,by omega⟩

theorem onlyOne (h : s.Catalogue sc) (prev : u.prev=s.prev)
    (way : Way u r xs x) (left : k∈xs.map s.g.block) (right : k∉ys.map s.g.block) :
    ∃i,i∈s.ls ∧ s.owner i=k ∧ stream h xs i + stream h ys i = s.sign i ∧ s.sign i≠0 := by
  obtain ⟨d,_,_,g,val⟩ := witness h prev way left
  obtain ⟨i,nz⟩ := g.live
  obtain ⟨o,m,v⟩ := g.used i nz
  change s.owner i=k at o
  have none : stream h ys i=0 := muted h (by rw [o];exact right)
  exact ⟨i,m,o,by rw [val i o,none,Int.add_zero,v],fun n=>nz (v.trans n)⟩

theorem Parallel.odd (a : Parallel u r x y xs ys ks) (h : s.Catalogue sc)
    (prev : u.prev=s.prev) (m : k∈ks) :
    ∃i,i∈s.ls ∧ s.owner i=k ∧ stream h xs i + stream h ys i = s.sign i ∧ s.sign i≠0 := by
  by_cases l : k∈xs.map s.g.block
  · by_cases p : k∈ys.map s.g.block
    · exact a.jointOdd h prev l p
    exact onlyOne h prev a.left l p
  obtain ⟨i,n,o,v,d⟩ := onlyOne h prev a.right (((a.uses k).mp m).resolve_left l) l
  exact ⟨i,n,o,by rwa [Int.add_comm],d⟩

#print axioms arms
#print axioms Parallel.low
#print axioms Parallel.jointOdd
#print axioms onlyOne
#print axioms Parallel.odd
end PortChart.Street.Spool
