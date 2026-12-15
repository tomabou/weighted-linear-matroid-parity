import PortChartVisitedPay

/-! Every visited local arm carries a real pair.  A word occupies a cut
only if it has an actual ground label in that cut; arbitrary extra
dummy pairs, though balanced, would not satisfy this stronger property. -/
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

def Occupies (u : Input F P) (w : Books P) (L : List Nat) :=
  ∀ i∈L,∃ j∈L,j∈ends (graph u) ∧ ∀ k∈w.cs,w.sets k i=true → w.sets k j=true

theorem Occupies.flat {f : Nat→List Nat} (h : ∀ i∈L,Occupies u w (f i)) :
    Occupies u w (L.flatMap f) := by
  intro i m
  obtain ⟨a,ma,mi⟩ := List.mem_flatMap.mp m
  obtain ⟨j,mj,g,p⟩ := h _ ma i mi
  exact ⟨j,List.mem_flatMap.mpr ⟨_,ma,mj⟩,g,p⟩

theorem Occupies.append (p : Occupies u w L) (q : Occupies u w H) :
    Occupies u w (L++H) := by
  intro i m
  rcases List.mem_append.mp m with l|h
  · obtain ⟨j,mj,g,z⟩ := p i l
    exact ⟨j,List.mem_append_left _ mj,g,z⟩
  obtain ⟨j,mj,g,z⟩ := q i h
  exact ⟨j,List.mem_append_right _ mj,g,z⟩

variable [IntModule P]
theorem Occupies.lift (p : Occupies u w L) (st : a.s.before c=some r)
    (sub : L⊆H)
    (link : ∀ i∈H, ∃ x∈L, ∀ k∈w.cs,w.sets k i=true → w.sets k x=true)
    (same : ∀ i∈H, ∀ j∈L,area a c t i=true → area a c t j=true) :
    Occupies u (w.folder a c t b) H := by
  intro i mi
  obtain ⟨x,mx,l⟩ := link i mi
  obtain ⟨j,mj,g,z⟩ := p _ mx
  refine ⟨j,sub mj,g,?_⟩
  unfold Books.folder
  dsimp only
  rw [st]
  let k := Desk.spare w.cs
  let v := w.attach k (area a c t) (joint a t b r) (posted w a c t b)
  have free : k∉w.cs := fun m=>Nat.lt_irrefl _ (Desk.spareGt m)
  change ∀ l∈v.cs,v.sets l i=true → v.sets l j=true
  intro n mn
  rcases List.mem_cons.mp mn with eq|old
  · subst n
    rw [show v.sets k=area a c t from ite_eq_left rfl]
    exact same _ mi _ mj
  have prev : v.link n=w.link n ∧ v.sets n=w.sets n ∧ v.q n=w.q n :=
    Books.atOld free old
  rw [prev.2.1]
  exact fun e=>z n old (l _ old e)

theorem Occupies.outer (p : Occupies u w L) (st : a.s.before c=some r)
    (fr : a.shelf.Fresh (a.tag c t b)) (axis : L⊆a.shelf.axes)
    (off : ∀ j∈L,a.s.g.block j∉c.keys a.s.g.block) :
    Occupies u (w.folder a c t b) L := by
  refine p.lift st (fun _ m=>m) (fun i mi=>⟨i,mi,fun _ _ e=>e⟩) ?_
  intro i mi _ _ on
  rcases _root_.of_decide_eq_true on with rfl|ok
  · exact False.elim (fr.1 (axis mi))
  exact False.elim (off _ mi ok.2)

theorem Occupies.inner (p : Occupies u w L) (net : Network u a mark w)
    (st : a.s.before c=some r) (fr : a.shelf.Fresh (a.tag c t b))
    (atI : i∈L) (on : ∀ j∈L,area a c t j=true) :
    Occupies u (w.folder a c t b) (b::t::L) := by
  refine p.lift st (fun _ m=>List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)) ?_
    (fun _ _ _ m _=>on _ m)
  intro j m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨i,atI,fun _ mk e=>False.elim (fr.2.1 (net.loc.scope _ mk _ e))⟩
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨i,atI,fun _ mk e=>False.elim (fr.1 (net.loc.scope _ mk _ e))⟩
  exact ⟨j,m,fun _ _ e=>e⟩

variable [Field F] [LE P]

structure Bountiful (u : Input F P) (a : Desk F P) (mark : Nat→Option Nat) (w : Books P)
    (xs : Nat→List Nat) : Prop where
  wards : Wards u a mark w xs
  full : ∀ i b,a.s.g.role i=.plus → mark (a.s.g.block i)=some b → Occupies u w (b::xs i)

theorem Bountiful.first (net : Ports a mark w) (free : w.cs=[]) :
    Bountiful u a mark w xs := by
  refine ⟨Wards.atStart net free,?_⟩
  intro i b _ m
  obtain ⟨j,mj,_⟩ := net.top _ _ m
  rw [free] at mj
  contradiction

variable [DecidableEq F] [DecidableLE P] {sc : Scalars P}

theorem Station.barePoint (h : Station sc u s w) (si : s.desk.s.g.role i=.plus)
    (off : s.mark (s.desk.s.g.block i)=none) (ax : j∈s.desk.shelf.axes)
    (same : s.desk.s.g.block j=s.desk.s.g.block i) : j∈ends (graph u) := by
  obtain ⟨e,he,both⟩ := h.plain.tiny _ (h.armed.ready.live.live si) off
  rcases (both _ ax).mp same with rfl|rfl
  · exact (split_dummy _).subset (List.mem_append_left _ (List.mem_map_of_mem he))
  exact (split_dummy _).subset (List.mem_append_right _ (List.mem_map_of_mem he))

theorem Bountiful.nonroot (p : Bountiful u s.desk s.mark w xs) (h : Station sc u s w)
    (f : Forward s.desk s.mark)
    (si : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=some r) :
    Occupies u w ((notes s.desk s.mark xs).I i ++ (notes s.desk s.mark xs).J i) := by
  cases mb : s.mark (s.desk.s.g.block i) with
  | none =>
    simp only [notes,ite_eq_left mb,List.cons_append,List.nil_append]
    intro j m
    refine ⟨j,m,?_,fun _ _ e=>e⟩
    have v := h.armed.ready.live
    have gate := v.book.entrance si pr
    rcases List.mem_cons.mp m with rfl|m
    · exact h.barePoint si mb (v.bound _ gate.1) gate.2
    obtain rfl := List.mem_singleton.mp m
    exact h.barePoint si mb (v.live si) rfl
  | some b =>
    have ne : s.mark (s.desk.s.g.block i)≠none := by rw [mb];exact Option.some_ne_none _
    simpa only [notes,ite_eq_right ne,h.markedGate f si pr mb,List.cons_append,List.nil_append]
      using p.full _ _ si mb

theorem Bountiful.atOrigin (h : Station sc u s w)
    (si : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=none) :
    Occupies u w ((notes s.desk s.mark xs).J i) := by
  have mb := h.plain.root _ si pr
  simp only [notes,ite_eq_left mb]
  intro j m
  obtain rfl := List.mem_singleton.mp m
  exact ⟨_,List.mem_singleton_self _,h.barePoint si mb (h.armed.ready.live.live si) rfl,
    fun _ _ e=>e⟩

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {z : Frontline F P} {δ : Lex P}

theorem Bountiful.roll (p : Bountiful u s.desk s.mark w xs) (h : Station sc u s w)
    (f : Forward s.desk s.mark) (period : Season s w)
    (hit : s.desk.meet=some (x,y)) (fork : Fork h.armed.ready.live.family x y c)
    (st : s.desk.s.before c=some r) (keep : s.desk.s.keep c i) :
    Occupies u w (spanOld s.desk (notes s.desk s.mark xs) c i) := by
  have v := h.armed.ready.live
  have wind := h.escrow.window v h.shield.openEdges
  have req := p.wards.request h f (period.atMeet v hit) fork st keep
  obtain ⟨⟨o,l,r⟩,eq,t⟩ := v.found hit
  have edge := (v.collisionEdge wind l r o).mpr ⟨t,eq⟩
  have loc := v.locality wind (p.wards.ports h f)
  have wr := Branch.selected (richFork v fork) st edge o loc req
  apply Occupies.flat
  intro j mj
  have u := wr.toRoll.all j mj
  obtain ⟨r,pr⟩ := u.parent
  exact p.nonroot h f u.live pr

theorem Bountiful.folded (p : Bountiful u s.desk s.mark w xs) (h : Station sc u s w)
    (f : Forward s.desk s.mark) (period : Season s w)
    (hit : s.desk.meet=some (x,y)) (fork : Fork h.armed.ready.live.family x y c)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) :
    Bountiful u (s.desk.clip c t b) (Desk.Response.fuse.next s.desk c b s.mark)
      (w.folder s.desk c t b) (inscribe s.desk s.mark c t xs) := by
  refine ⟨p.wards.folded h f period hit fork fr,?_⟩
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
    have q := p.wards.written h f period hit fork st keep
    exact (p.roll h f period hit fork st keep).inner h.escrow.toNetwork st fr q.target
      (fun j m=>decide_eq_true (.inr ⟨q.axis m,q.mask j m⟩))
  have old := (plan.atOld v.book off i).mp ⟨si,rfl⟩
  have outside : s.desk.s.g.block i∉c.keys s.desk.s.g.block :=
    fun e=>off (old.2 ▸ e)
  simp only [Desk.Response.next,ite_eq_right (plan.away off),ite_eq_right off] at m
  have key : s.mark (s.desk.s.g.block i)=some z := (congrArg s.mark old.2).trans m
  rw [inscribe,ite_eq_right outside]
  have q := p.wards i z old.1 key
  have zc := h.escrow.marks _ _ key
  apply (p.full i z old.1 key).outer st fr
  · intro j mj
    rcases List.mem_cons.mp mj with rfl|m
    · exact zc.1
    exact q.axis m
  intro j mj
  rcases List.mem_cons.mp mj with rfl|m
  · rw [zc.2.1];exact outside
  exact fun yes=>outside ((q.group j m) ▸ yes)

omit [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem Bountiful.clock (p : Bountiful u s.desk s.mark w xs) (h : Station sc u s w)
    (season : Season s w) (f : Forward s.desk s.mark) (pos : 0<δ) :
    Bountiful u (s.shift δ).desk (s.shift δ).mark (w.tick s.desk s.mark δ) xs :=
  ⟨p.wards.clock h season f pos,p.full⟩

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem Bountiful.awake (p : Bountiful u s.desk s.mark w xs) (h : Station sc u s w)
    (f : Forward s.desk s.mark)
    (m : j∈s.desk.shelf.axes) (idle : s.desk.s.g.role j=.idle) (i : Nat) :
    Bountiful u (s.rising i j).desk (s.rising i j).mark w xs := by
  refine ⟨p.wards.awake h f m idle i,?_⟩
  intro y d live mb
  change s.mark (s.desk.s.g.block y)=some d at mb
  have role := f _ _ mb
  have diff : s.desk.s.g.block y≠s.desk.s.g.block j := by
    intro eq
    have ne : j≠d := by intro e;rw [e,role] at idle;contradiction
    have no := h.ports.sweep _ _ mb j m eq.symm ne (.inr idle)
    rw [role,idle] at no
    contradiction
  have on := (Desk.Discovery.off (x:=i) (p:=s.pool j) diff).1.symm.trans live
  exact p.full _ _ on mb

omit [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem Bountiful.sweep (p : Bountiful u s.desk s.mark w xs)
    (trail : Sweeper.Pass sc u w s L z) : Bountiful u z.desk z.mark w xs := by
  refine ⟨p.wards.sweep trail,?_⟩
  obtain ⟨book,mark,_⟩ := trail.structural
  intro i b si mb
  rw [book] at si
  rw [mark,book] at mb
  exact p.full i b si mb

theorem Bountiful.step (p : Bountiful u s.desk s.mark w xs) (h : OpenPhase sc u s w)
    (season : Season s w) (cl : Sweeper.Clear s) (step : s.next=some z) :
    Bountiful u z.desk z.mark (w.next s) (pencil s w xs) := by
  have v := h.base.armed.ready.live
  unfold Frontline.next at step
  unfold Books.next pencil
  cases m : s.desk.meet with
  | none =>
    rw [m] at step
    cases e : s.desk.discover with
    | none => simp [e] at step
    | some ij =>
      obtain ⟨i,j⟩ := ij
      simp only [e,Option.some.injEq] at step
      subst z
      obtain ⟨_,_,idle,_,hit⟩ := v.discovered e
      exact p.awake h.base h.forward (Shelf.places v.sparse hit).2 idle i
  | some ij =>
    obtain ⟨i,j⟩ := ij
    rw [m] at step
    by_cases eq : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left eq,Option.some.injEq] at step
      subst z
      let c := s.desk.indexedFork i j
      let t := s.desk.vacant
      let how := s.desk.route s.mark c
      have resp : how=.fuse := (cl.structural h m eq).1
      change Bountiful u (how.apply s.desk c t (t+1)) (how.next s.desk c (t+1) s.mark)
        (w.respond s.desk c t (t+1) how) (inscribe s.desk s.mark c t xs)
      rw [resp]
      exact p.folded h.base h.forward season m (v.forkRead m eq) (s.desk.fresh c)
    simp [eq] at step

def busyWell (u : Input F P) (s : Frontline F P) (w : Books P) (xs : Nat→List Nat) :=
  Bountiful u s.desk s.mark w xs

theorem trackBusy (sc : Scalars P) (u : Input F P) :
    Sweeper.Hook sc u pencil (busyWell u) :=
  ⟨fun base _ season p _ _ pos=>Bountiful.clock p base.base season base.forward pos,
    fun base _ season p clear step=>Bountiful.step p base season clear step,
    fun _ _ _ p trail=>Bountiful.sweep p trail⟩


#print axioms Occupies.flat
#print axioms Occupies.append
#print axioms Occupies.lift
#print axioms Occupies.outer
#print axioms Occupies.inner
#print axioms Bountiful.first
#print axioms Station.barePoint
#print axioms Bountiful.nonroot
#print axioms Bountiful.atOrigin
#print axioms Bountiful.roll
#print axioms Bountiful.folded
#print axioms Bountiful.clock
#print axioms Bountiful.awake
#print axioms Bountiful.sweep
#print axioms Bountiful.step
#print axioms trackBusy
end PortChart.Exit
