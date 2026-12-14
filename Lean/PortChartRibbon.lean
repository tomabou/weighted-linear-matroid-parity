import PortChartMarks
/-!
# An arbitrary actual sender determines its own route

The geometry of an occupied forward unit identifies every exposed
non-sender with the same gate. A marked terminal word is protected
by its strictly positive own cut. Thus the chosen arm is a ribbon
of live, pair-complete blocks with exactly one matching.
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

variable [Field F] [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [OrderedAdd P] {sc : Scalars P}

theorem enrichedWay (v : a.LiveState sc) (e : Way v.family i L j) :
    Way (v.book.allUnits v.unused) i L j := by
  induction e with
  | last z => exact .last z
  | next s p _ ih => exact .next s p ih

theorem richFork (v : a.LiveState sc) (e : Fork v.family x y c) :
    Fork (v.book.allUnits v.unused) x y c :=
  ⟨enrichedWay v e.left,enrichedWay v e.right,e.share,e.nonempty,e.unique,e.above⟩

/-- Word routed from the old entries and exits, without the two fresh labels. -/
def spanOld (a : Desk F P) (d : Diary) (c : Cutout) (i : Nat) :=
  (Branch.choose a.s.g c i).flatMap (fun j=>d.I j++d.J j)

variable [DecidableEq F] [DecidableLE P]

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Wards.lock (p : Wards u s.desk s.mark w xs) (h : Station sc u s w)
    (paid : w.paidAll) (si : s.desk.s.g.role i=.plus) :
    Branch.Lock (w.wires s.desk) ((notes s.desk s.mark xs).J i) := by
  cases mb : s.mark (s.desk.s.g.block i) with
  | none =>
    simp only [notes,ite_eq_left mb]
    exact .inl (fun _ _ l r=>(List.mem_singleton.mp l).trans (List.mem_singleton.mp r).symm)
  | some b =>
    have ne : s.mark (s.desk.s.g.block i)≠none := by rw [mb];exact Option.some_ne_none _
    simp only [notes,ite_eq_right ne]
    obtain ⟨k,m,_,top⟩ := h.ports.top _ _ mb
    have word := p i b si mb
    exact .inr ⟨_,⟨k,m,paid _ m,rfl⟩,fun j mj=>(top _ (word.axis mj)).mpr
      ⟨word.group _ mj,fun eq=>(List.nodup_cons.mp word.nd).1 (eq ▸ mj)⟩⟩

noncomputable def Wards.atlas (p : Wards u s.desk s.mark w xs)
    (h : Station sc u s w) (f : Forward s.desk s.mark) :=
  h.armed.ready.live.bookAtlas (h.escrow.window h.armed.ready.live h.shield.openEdges) (p.ports h f)

theorem Wards.request (p : Wards u s.desk s.mark w xs) (h : Station sc u s w)
    (f : Forward s.desk s.mark) (paid : w.paidAll)
    (fork : Fork h.armed.ready.live.family x y c)
    (st : s.desk.s.before c=some r) (keep : s.desk.s.keep c i) :
    Branch.Request (p.atlas h f) c i := by
  have gate := fork.root
  have parent : s.desk.s.prev (s.desk.s.g.block c.neck)=some r := gate.2.2.trans st
  refine ⟨keep.2.1,fun si=>⟨p.lock h paid si,?_⟩,?_⟩
  · intro j mj
    have eq : j=s.desk.s.entry i := List.mem_singleton.mp mj
    subst j
    cases pr : s.desk.s.prev (s.desk.s.g.block i) with
    | some r => exact (h.armed.ready.live.book.parent _ _ si pr).2.2.1
    | none =>
      have pp : s.desk.s.before c=none := (fork.chamber keep.2.1 pr).2.2
      exact False.elim (Option.some_ne_none _ (st.symm.trans pp))
  intro q
  refine ⟨fun eq=>keep.2.2.resolve_left (by rw [st];exact Option.some_ne_none _)
    (h.justGate f gate.1 parent keep.1 eq q),?_⟩
  intro j seen eq
  obtain ⟨l,a⟩ := seen.parent
  have z := h.justGate f seen.live a keep.1 eq.symm q
  exact congrArg (fun k=>[k]) z.symm

theorem Wards.rollBundle (p : Wards u s.desk s.mark w xs) (h : Station sc u s w)
    (f : Forward s.desk s.mark)
    (q : Branch.Roll (h.armed.ready.live.book.allUnits h.armed.ready.live.unused) c L) :
    Bundle u w (tail (p.atlas h f) L) := by
  induction L with
  | nil =>
    simp only [tail,List.flatMap_nil]
    exact ⟨fun _ _=>iff_of_false (by simp) (by simp),Books.Visits.empty w⟩
  | cons i l ih =>
    have use := q.all i List.mem_cons_self
    obtain ⟨r,pr⟩ := use.parent
    have t : Branch.Roll (h.armed.ready.live.book.allUnits h.armed.ready.live.unused) c l :=
      ⟨(List.nodup_cons.mp q.nd).2,fun _ m=>q.all _ (List.mem_cons_of_mem _ m)⟩
    exact (p.bundle h f use.live pr).append (ih t)

theorem Wards.rollLive (p : Wards u s.desk s.mark w xs) (h : Station sc u s w)
    (f : Forward s.desk s.mark)
    (q : Branch.Roll (h.armed.ready.live.book.allUnits h.armed.ready.live.unused) c L) :
    tail (p.atlas h f) L ⊆ s.desk.shelf.axes := by
  intro i m
  obtain ⟨j,mj,word⟩ := List.mem_flatMap.mp m
  have use := q.all j mj
  obtain ⟨r,pr⟩ := use.parent
  rcases List.mem_append.mp word with a|a
  · have eq : i=s.desk.s.entry j := List.mem_singleton.mp a
    rw [eq]
    exact h.armed.ready.live.bound _ (h.armed.ready.live.book.entrance use.live pr).1
  exact p.notesLive h use.live a

structure Ribbon (u : Input F P) (a : Desk F P) (w : Books P) (c : Cutout) (r i : Nat)
    (L : List Nat) : Prop where
  target : i∈L
  axis : L⊆a.shelf.axes
  nd : L.Nodup
  mask : ∀ j∈L,a.s.g.block j∈c.keys a.s.g.block
  whole : Bundle u w L
  only : Unique (w.wires a) (holes (r::L) i)

variable [DecidableEq P]
theorem Wards.written (p : Wards u s.desk s.mark w xs) (h : Station sc u s w)
    (f : Forward s.desk s.mark) (period : Season s w)
    (hit : s.desk.meet=some (x,y)) (fork : Fork h.armed.ready.live.family x y c)
    (st : s.desk.s.before c=some r) (keep : s.desk.s.keep c i) :
    Ribbon u s.desk w c r i (spanOld s.desk (notes s.desk s.mark xs) c i) := by
  have v := h.armed.ready.live
  have wind := h.escrow.window v h.shield.openEdges
  have req := p.request h f (period.atMeet v hit) fork st keep
  obtain ⟨⟨o,l,r⟩,eq,t⟩ := v.found hit
  have edge := (v.collisionEdge wind l r o).mpr ⟨t,eq⟩
  have loc := v.locality wind (p.ports h f)
  have wr := Branch.selected (richFork v fork) st edge o loc req
  exact ⟨wr.target,p.rollLive h f wr.toRoll,wr.toRoll.ndOf loc,
    fun _ m=>wr.inside (A:=p.atlas h f) m,p.rollBundle h f wr.toRoll,wr.unique⟩

#print axioms enrichedWay
#print axioms richFork
#print axioms Wards.lock
#print axioms Wards.request
#print axioms Wards.rollBundle
#print axioms Wards.rollLive
#print axioms Wards.written
end PortChart.Exit
