import PortChartEscrowArea

/-! Closure of the owner-incidence identities for all currently stored cuts, including the new zero-price normal cut, under the actual conditional clip orientation. -/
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

open ForestLine.Executable.Desk (Response)
variable {w : Books P} {p : Nat → Lex P}

namespace Network
variable (old : Network u a mark w)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (fresh : a.shelf.Fresh (a.tag c t b))

include old g fresh in
omit [DecidableLE P] in
theorem prior {e : Nat × Nat} (m : e∈graph u) :
    (a.clip c t b).s.g.block e.1=(a.clip c t b).s.g.block e.2 ∧
    area a c t e.1=area a c t e.2 := by
  obtain ⟨l,r⟩ := bothEnds m
  have x := Desk.realAxis (a:=a) (g.part.mem_iff.mp l)
  have y := Desk.realAxis (a:=a) (g.part.mem_iff.mp r)
  exact ⟨sameBlock fresh x y (old.whole e m),areaOld fresh x y (old.whole e m)⟩

include old fresh in
omit [DecidableEq F] [DecidableLE P] in
theorem existing (m : k∈w.cs) :
    (a.clip c t b).s.g.block (w.link k).1=(a.clip c t b).s.g.block (w.link k).2 ∧
    area a c t (w.link k).1=area a c t (w.link k).2 := by
  obtain ⟨x,y⟩ := old.axes m
  exact ⟨sameBlock fresh x y (old.inner k m),areaOld fresh x y (old.inner k m)⟩

include old fresh in
omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem bare (m : k∈w.cs) (r : Nat) :
    w.sets k (joint a t b r).1=w.sets k (joint a t b r).2 := by
  have left : w.sets k t=false :=
    Bool.eq_false_iff.mpr (fun on=>fresh.1 (old.loc.scope k m _ on))
  have right : w.sets k b=false :=
    Bool.eq_false_iff.mpr (fun on=>fresh.2.1 (old.loc.scope k m _ on))
  unfold joint
  split
  · exact left.trans right.symm
  exact right.trans left.symm

include fresh in
omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem separates (r : Nat) : area a c t (joint a t b r).1 ≠ area a c t (joint a t b r).2 := by
  unfold joint;split <;> simp only [atTip,atBud fresh] <;> decide

include old g fresh in
omit [DecidableLE P] in
theorem source (stem : a.s.before c=none) (p : Nat → Lex P) :
    Network u (a.clip c t b) (Response.fuse.next a c b mark) {w with p:=p} := by
  refine ⟨?_,old.loc.persist fresh,old.unique,fun _ m=>(old.prior g fresh m).1,
    fun _ m=>(old.existing fresh m).1,old.real,old.own,?_⟩
  · have eq := old.layout.extend (a.tag c t b)
    have no : (a.tag c t b).stem=none := stem
    rw [ForestLine.Executable.Shelf.inserted,no] at eq
    exact eq
  intro k i m
  obtain ⟨live,key,off,_⟩ := old.afterMark fresh m
  exact ⟨live,key,off⟩

include old g fresh in
omit [DecidableLE P] in
theorem child (stem : a.s.before c=some r) (free : k∉w.cs) (p : Nat → Lex P) :
    Network u (a.clip c t b) (Response.fuse.next a c b mark)
      (w.attach k (area a c t) (joint a t b r) p) := by
  let U := area a c t
  let z := joint a t b r
  let out := w.attach k U z p
  have first : out.link k=z := ite_eq_left rfl
  have region : out.sets k=U := ite_eq_left rfl
  have rest (l : Nat) (m : l∈w.cs) : out.link l=w.link l ∧ out.sets l=w.sets l :=
    ⟨(Books.atOld free m).1,(Books.atOld free m).2.1⟩
  change Network _ _ _ out
  refine ⟨?_,?_,List.nodup_cons.mpr ⟨free,old.unique⟩,
    fun _ m=>(old.prior g fresh m).1,?_,?_,?_,?_⟩
  · have eq := old.layout.extend (a.tag c t b)
    have yes : (a.tag c t b).stem=some r := stem
    rw [ForestLine.Executable.Shelf.inserted,yes] at eq
    unfold out
    rw [Books.axesAt free]
    exact eq
  · have member := fun i m=>areaInside fresh stem (i:=i) m
    exact (old.loc.persist fresh).widened (fun i m=>(member i m).1)
      (fun i j x y=>(member i x).2.trans (member j y).2.symm) k
  · intro l m
    rcases List.mem_cons.mp m with rfl|prev
    · rw [first]
      have key := a.s.stemKey c t b
      unfold z joint
      split
      · exact key.1.trans key.2.symm
      exact key.2.trans key.1.symm
    rw [(rest l prev).1];exact (old.existing fresh prev).1
  · intro l m e he
    rcases List.mem_cons.mp m with rfl|prev
    · rw [region];exact (old.prior g fresh he).2
    rw [(rest l prev).2];exact old.real l prev e he
  · intro l m n v
    rcases List.mem_cons.mp m with h|prev
    · subst l
      rw [region]
      rcases List.mem_cons.mp v with hn|before
      · subst n;rw [first];exact iff_of_true (separates fresh r) rfl
      rw [(rest n before).1]
      exact iff_of_false (fun eq=>eq (old.existing fresh before).2)
        (fun eq=>free (eq.symm ▸ before))
    rw [(rest l prev).2]
    rcases List.mem_cons.mp v with hn|before
    · subst n;rw [first]
      exact iff_of_false (fun eq=>eq (old.bare fresh prev r)) (fun eq=>free (eq ▸ prev))
    rw [(rest n before).1];exact old.own l prev n before
  · intro l i m
    obtain ⟨live,key,off,away⟩ := old.afterMark fresh m
    refine ⟨live,key,?_⟩
    intro j mj
    rcases List.mem_cons.mp mj with hj|before
    · subst j;rw [region];exact away
    rw [(rest j before).2]; exact off j before

#print axioms source
#print axioms child
end Network
end Exit
end PortChart
