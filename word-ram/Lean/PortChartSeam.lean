import PortChartRibbon

/-!
# Both halves of the new bud pair are recorded exactly once

This is an identity on the actual normalized mask dictionary, including
zero-price gates. No restriction on the orientation of the parent row.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

open ParityBR ParityBRUnique ParitySenderCuts
variable {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}

variable [Field F] [DecidableEq F] [IntModule P]

theorem Bundle.sibling (p : Bundle u w L) (net : Network u a mark w)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (st : a.s.before c=some r) (t b : Nat)
    (shared : ∀ j∈a.shelf.axes,j∈H ↔ j∈L) (both : t∈H ↔ b∈H)
    (paid : ∀ j∈H,area a c t j=true→t∈H) : Bundle u (w.folder a c t b) H := by
  refine ⟨?_,?_⟩
  · intro e m
    obtain ⟨i,j,_⟩ := net.realAxes g m
    rw [shared _ i,shared _ j,p.real _ m]
  unfold Books.folder
  dsimp only
  rw [st]
  let k := Desk.spare w.cs
  let z := w.attach k (area a c t) (joint a t b r) (posted w a c t b)
  have free : k∉w.cs := fun m=>Nat.lt_irrefl _ (Desk.spareGt m)
  change z.Visits H
  intro j mj
  rcases List.mem_cons.mp mj with eq|old
  · subst j
    rw [show z.link k=joint a t b r from ite_eq_left rfl,show z.sets k=area a c t from ite_eq_left rfl]
    unfold joint
    split
    · exact ⟨both,paid⟩
    exact ⟨both.symm,fun _ mi on=>both.mp (paid _ mi on)⟩
  have same : z.link j=w.link j ∧ z.sets j=w.sets j ∧ z.q j=w.q j :=
    Books.atOld free old
  obtain ⟨l,y⟩ := net.axes old
  rw [same.1,same.2.1,shared _ l,shared _ y]
  exact ⟨(p.saved _ old).1,fun i m on=>(p.saved _ old).2 i
    ((shared _ (net.loc.scope _ old _ on)).mp m) on⟩

theorem Bundle.outer (p : Bundle u w L) (net : Network u a mark w)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (st : a.s.before c=some r) (fr : a.shelf.Fresh (a.tag c t b)) (axis : L⊆a.shelf.axes)
    (off : ∀ j∈L,a.s.g.block j∉c.keys a.s.g.block) : Bundle u (w.folder a c t b) L := by
  apply p.sibling net g st t b (fun _ _=>Iff.rfl)
  · exact iff_of_false (fun m=>fr.1 (axis m)) (fun m=>fr.2.1 (axis m))
  intro j mj on
  rcases _root_.of_decide_eq_true on with rfl|m
  · exact mj
  exact False.elim (off j mj m.2)

theorem Bundle.inner (p : Bundle u w L) (net : Network u a mark w)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (st : a.s.before c=some r) (fr : a.shelf.Fresh (a.tag c t b)) :
    Bundle u (w.folder a c t b) (b::t::L) := by
  have here : t ∈ b::t::L := List.mem_cons_of_mem _ List.mem_cons_self
  apply p.sibling net g st t b _ (iff_of_true here List.mem_cons_self) (fun _ _ _=>here)
  intro j mj
  have ne : j≠t ∧ j≠b := Shelf.freed fr mj
  simp [ne.1,ne.2]

variable [LE P] {sc : Scalars P}
theorem Ward.outside {z : Nat} (q : Ward u a w i z L) (net : Network u a mark w)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (st : a.s.before c=some r) (fr : a.shelf.Fresh (a.tag c t b))
    (off : a.s.g.block i∉c.keys a.s.g.block) (mb : mark (a.s.g.block i)=some z) :
    Ward u (a.clip c t b) (w.folder a c t b) i z L := by
  have ext (j : Nat) (m : j∈L) : a.s.g.block j∉c.keys a.s.g.block :=
    fun yes=>off ((q.group j m) ▸ yes)
  have out (j : Nat) (m : j∈L) : (a.tag c t b).inside j=false :=
    Bool.eq_false_iff.mpr (fun yes=>ext j m ((Shelf.inside fr (q.axis m)).mp yes))
  have zc := net.marks _ _ mb
  have old := w.foldPos a c t b
  refine ⟨q.here,q.nd,fun _ m=>Shelf.axisRead.mpr (.inl (q.axis m)),
    fun j m=>sameBlock fr (q.axis m) (q.axis q.here) (q.group _ m),
    q.whole.outer net g st fr ?_ ?_,?_⟩
  · intro j mj
    rcases List.mem_cons.mp mj with rfl|m
    · exact zc.1
    exact q.axis m
  · intro j mj
    rcases List.mem_cons.mp mj with rfl|m
    · rw [zc.2.1];exact off
    exact ext j m
  apply Transfer.fixed _ _ _ q.only
  · intro j m k n _
    exact w.sameWire fr (q.axis m.1) (q.axis n.1) ((out j m.1).trans (out k n.1).symm)
  · exact fun C h=>.inr ⟨C,(old C).mp h,fun _ _=>Iff.rfl⟩
  exact fun C h=>.inr ⟨C,(old C).mpr h,fun _ _=>Iff.rfl⟩

variable [DecidableLE P]

theorem Ribbon.inside (q : Ribbon u a w c r i L) (h : Escrow sc u a mark w)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u)))
    (v : a.LiveState sc) {units : ParityUnits.Units a.s.g Nat}
    (prev : units.prev=a.s.prev) (f : Fork units x y c)
    (st : a.s.before c=some r) (fr : a.shelf.Fresh (a.tag c t b)) :
    Ward u (a.clip c t b) (w.folder a c t b) i b (t::L) := by
  have part (j : Nat) (m : j∈t::L) : area a c t j=true := by
    rcases List.mem_cons.mp m with rfl|p
    · exact atTip ..
    exact decide_eq_true (.inr ⟨q.axis p,q.mask j p⟩)
  have miss : b∉L := fun m=>fr.2.1 (q.axis m)
  have miss' : t∉L := fun m=>fr.1 (q.axis m)
  have pt : i∈t::L := List.mem_cons_of_mem _ q.target
  refine ⟨pt,?_,fun j m=>(areaInside fr st (part j m)).1,
    fun j m=>(areaInside fr st (part j m)).2.trans (areaInside fr st (part i pt)).2.symm,
    q.whole.inner h.toNetwork g st fr,
    h.image v prev f fr st (fun _ m=>q.axis m) q.mask q.target q.only⟩
  have ne : b≠t := fr.2.2.symm
  simp only [List.nodup_cons,List.mem_cons,_root_.not_or]
  exact ⟨⟨ne,miss⟩,miss',q.nd⟩

def inscribe (a : Desk F P) (mark : Nat→Option Nat) (c : Cutout) (t : Nat)
    (xs : Nat→List Nat) (i : Nat) :=
  if a.s.g.block i∈c.keys a.s.g.block then t :: spanOld a (notes a mark xs) c i else xs i

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem Wards.folded (p : Wards u s.desk s.mark w xs) (h : Station sc u s w)
    (f : Forward s.desk s.mark) (period : Season s w)
    (hit : s.desk.meet=some (x,y)) (fork : Fork h.armed.ready.live.family x y c)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) :
    Wards u (s.desk.clip c t b) (Desk.Response.fuse.next s.desk c b s.mark)
      (w.folder s.desk c t b) (inscribe s.desk s.mark c t xs) := by
  have v := h.armed.ready.live
  obtain ⟨r,st⟩ := h.plain.normal v fork (v.found hit).2.2
  have plan := v.book.plan (b:=v.family) rfl rfl fork (v.free fr)
  intro i z si m
  change (s.desk.s.fold c t b).g.role i=.plus at si
  change Desk.Response.fuse.next s.desk c b s.mark ((s.desk.s.fold c t b).g.block i)=some z at m
  rcases plan.remains si v.book with eq|off
  · have keep := (plan.atLeader v.book _).mp ⟨si,eq⟩
    have inC : s.desk.s.g.block i∈c.keys s.desk.s.g.block := keep.2.1
    rw [eq,Band.put st s.mark b] at m
    obtain rfl := Option.some.inj m
    rw [inscribe,ite_eq_left inC]
    exact (p.written h f period hit fork st keep).inside h.escrow h.armed.ready.table v
      (units:=v.family) rfl fork st fr
  have old := (plan.atOld v.book off i).mp ⟨si,rfl⟩
  have outside : s.desk.s.g.block i∉c.keys s.desk.s.g.block :=
    fun e=>off (old.2 ▸ e)
  simp only [Desk.Response.next,ite_eq_right (plan.away off),ite_eq_right off] at m
  have key : s.mark (s.desk.s.g.block i)=some z := (congrArg s.mark old.2).trans m
  rw [inscribe,ite_eq_right outside]
  exact (p i z old.1 key).outside h.escrow.toNetwork h.armed.ready.table st fr outside key

#print axioms Bundle.sibling
#print axioms Bundle.outer
#print axioms Bundle.inner
#print axioms Ward.outside
#print axioms Ribbon.inside
#print axioms Wards.folded
end PortChart.Exit
