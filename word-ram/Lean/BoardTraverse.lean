import BoardCascade
/-!
Executable reattachment of arbitrary-length itineraries. No LiveState
is asserted while old exterior children are temporarily orphaned. Each
individual wake nevertheless has an actual nonzero, tight discovery
and a vacant receiver block.
-/
namespace BoardCalendar.Log
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable BoardWalk
open ForestLine (Touch)
variable {F P : Type} {s z : Log F P} {q : Tiles} {pool : Nat → Roster}
  {r d e p i j level u off k : Nat} {xs : Legs} {G : ParityBR.Graph Nat}

theorem DrivenLoc (layout : q.Layout G) (n : s.Named q off)
    (v : Driven q pool i j) :
    s.desk.s.g.block i = off+q.key i ∧ s.desk.s.g.block j = off+q.key i := by
  obtain ⟨li,it,_⟩ := layout.pairFacts v.1
  obtain ⟨lj,jt,_⟩ := layout.pairFacts v.1.swap
  exact ⟨n i (Tiles.listed.mp li).1 it,
    (n j (Tiles.listed.mp lj).1 jt).trans (congrArg (off+·) v.1.1)⟩

theorem Named.ofRoute {arc : Nat → Nat → Prop} (n : s.Named q off)
    (layout : q.Layout G) (rt : Route (Driven q pool) arc i j xs) :
    s.Within q off xs :=
  fun _ _ m => (DrivenLoc layout n (rt.member m)).1

theorem booked (v : Driven q pool i j)
    (apart : (pool (q.key i)).stem ∉ (pool (q.key i)).ports)
    (addr : s.desk.s.g.block i = s.desk.s.g.block j)
    (rank : s.desk.s.depth (s.desk.s.g.block r) = level) :
    (s.wake (pool (q.key i)) r i).Booked q pool r level i j := by
  have send := (v.release apart).2
  refine ⟨addr,by simp [wake,enter,Desk.wake,Book.wake],by simp [wake,enter,Desk.wake,Book.wake],
    by simp [wake,enter,Desk.wake,Book.wake,rank],?_,?_⟩
  · exact (Desk.Discovery.inside (a:=s.desk) (p:=pool (q.key i)) (x:=r) addr.symm).1.mpr send
  exact fun _ eq => Desk.Discovery.inside (a:=s.desk) (p:=pool (q.key i)) (x:=r) eq

theorem Vacant.next (v : s.Vacant q off ((i,j)::xs))
    (pos : s.desk.s.g.block i = off + q.key i)
    (nd : (keys q.key ((i,j)::xs)).Nodup) :
    (s.wake (pool (q.key i)) r i).Vacant q off xs := by
  intro k m x plus eq
  have ne : s.desk.s.g.block x ≠ s.desk.s.g.block i := by
    intro same
    have kh : q.key i = k := Nat.add_left_cancel (pos.symm.trans (same.symm.trans eq))
    exact (List.nodup_cons.mp nd).1 (show q.key i ∈ keys q.key xs from kh.symm ▸ m)
  have old := (Desk.Discovery.off (a:=s.desk) (p:=pool (q.key i)) (x:=r) ne).1.symm.trans plus
  exact v _ (List.mem_cons_of_mem _ m) x old eq

theorem Rest.next (v : s.Rest ((i,j)::xs)) (loc : s.Within q off ((i,j)::xs))
    (nd : (keys q.key ((i,j)::xs)).Nodup) :
    (s.wake (pool (q.key i)) r i).Rest xs := by
  intro x y m
  have eq := loc x y (List.mem_cons_of_mem _ m)
  have pos := loc i j List.mem_cons_self
  have ne : s.desk.s.g.block x ≠ s.desk.s.g.block i := by
    intro same
    have kh : q.key x = q.key i := Nat.add_left_cancel (eq.symm.trans (same.trans pos))
    exact (List.nodup_cons.mp nd).1 (List.mem_map.mpr ⟨(x,y),m,kh⟩)
  exact (Desk.Discovery.off (a:=s.desk) (p:=pool (q.key i)) (x:=r) ne).1.trans
    (v _ _ (List.mem_cons_of_mem _ m))

variable [Field F] [IntModule P] [LE P] {sc : Scalars P}

def Contact (s : Log F P) (i j : Nat) :=
  Touch s.desk.shelf.M i j ∧ s.desk.s.g.h i + s.desk.s.g.h j = 0

def Authorized (q : Tiles) (pool : Nat → Roster) : Log F P → Nat → Legs → Prop
  | _,_,[] => True
  | s,r,(i,j)::xs => s.desk.Discovery r i ∧ Authorized q pool (s.wake (pool (q.key i)) r i) j xs

theorem traverse (sc : Scalars P) (layout : q.Layout G)
    (apart : ∀ k ∈ q.units, (pool k).stem ∉ (pool k).ports)
    (n : s.Named q off) (vac : s.Vacant q off xs) (idle : s.Rest xs)
    {arc : Nat → Nat → Prop} (links : ∀ x y, arc x y → s.Contact x y)
    (rt : Route (Driven q pool) arc e p xs)
    (nd : (keys q.key xs).Nodup)
    (send : s.desk.s.g.role r = .plus) (hit : s.Contact r e)
    (rank : s.desk.s.depth (s.desk.s.g.block r) = level) :
    let z := cascade q pool s r xs
    History sc s z ∧ Authorized q pool s r xs ∧ z.Packed q pool r level xs := by
  induction rt generalizing s r level with
  | @one i j v =>
    obtain ⟨l,rj⟩ := DrivenLoc layout n v
    have free := fun x hx => mt (fun eq => Eq.trans eq l) (vac _ List.mem_cons_self x hx)
    refine ⟨.reattach (pool (q.key i)) r i free,
      ⟨⟨send,idle i j List.mem_cons_self,hit.1,hit.2⟩,trivial⟩,
      booked v (apart _ v.1.2.1) (l.trans rj.symm) rank,trivial⟩
  | @step i j x w tail v edge path ih =>
    obtain ⟨l,rj⟩ := DrivenLoc layout n v
    have free := fun x hx => mt (fun eq => Eq.trans eq l) (vac _ List.mem_cons_self x hx)
    have bk := booked v (apart _ v.1.2.1) (l.trans rj.symm) rank
    have v0 := n.ofRoute layout path
    have loc := n.ofRoute layout (Route.step v edge path)
    let z := s.wake (pool (q.key i)) r i
    have parent : z.desk.s.depth (z.desk.s.g.block j) = level+1 := by
      rw [←bk.address]; exact bk.rank
    obtain ⟨h1,h2,h3⟩ := ih (s:=z) (r:=j) (level:=level+1) n (vac.next l nd)
      (idle.next loc nd) links (List.nodup_cons.mp nd).2 bk.exit (links _ _ edge) parent
    have offkey : ∀ k ∈ keys q.key tail, s.desk.s.g.block i ≠ off+k := by
      intro k m eq
      have eqk := Nat.add_left_cancel (l.symm.trans eq)
      exact (List.nodup_cons.mp nd).1 (show q.key i ∈ keys q.key tail from eqk.symm ▸ m)
    exact ⟨.thenDo (.reattach (pool (q.key i)) r i free) h1,
      ⟨⟨send,idle i j List.mem_cons_self,hit.1,hit.2⟩,h2⟩,
      bk.cascadeStep v0 offkey,h3⟩

#print axioms traverse
end BoardCalendar.Log
