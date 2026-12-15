import BoardDebits
/-!
All parent constraints on the reconstructed prefix. In particular an
external child does not keep an obsolete address after the old bud
was erased, nor does any edge use the pre-Schur support as a substitute.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  RebuildGeometry RebuildLive RebuildRetire RebuildMachine RebuildBorderShape BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] {s z : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d u level l : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster} {xs : Legs}

namespace Log

def Wired (s : Log F P) (l : Nat) :=
  ∀ x, s.desk.s.prev l = some x →
    s.desk.s.g.role x = .plus ∧ s.desk.s.depth (s.desk.s.g.block x) < s.desk.s.depth l ∧
    s.desk.s.g.role (s.desk.s.gate l) ≠ .plus ∧
    s.Contact x (s.desk.s.gate l)

omit [Field F] [IntModule P] [LE P] in
theorem Packed.atLeg {arc : Nat → Nat → Prop} (path : Route (Driven q pool) arc e p xs)
    (h : z.Packed q pool r level xs) (mem : (i,j) ∈ xs) :
    ∃ root lev, z.Booked q pool root lev i j := by
  induction path generalizing r level with
  | one v =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact ⟨_,_,h.1⟩
  | step v x p ih =>
    rcases List.mem_cons.mp mem with eq|m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨_,_,h.1⟩
    exact ih h.2 m

omit [LE P] in
theorem Booked.wired (h : z.Booked q pool r level i j)
    (roster : (pool (q.key i)).stem ∉ (pool (q.key i)).ports)
    (send : z.desk.s.g.role r = .plus) (hit : z.Contact r i)
    (depth : z.desk.s.depth (z.desk.s.g.block r) = level) :
    z.Wired (z.desk.s.g.block i) := by
  intro x eq
  rw [h.parent] at eq
  obtain rfl := Option.some.inj eq
  rw [h.input,h.rank,depth]
  refine ⟨send,Nat.lt_succ_self _,?_,hit⟩
  intro yes
  have q := (h.states _ rfl).1.mp yes
  rw [Roster.send] at q
  split at q
  next same => exact roster (same ▸ q)
  next ne => exact ne q

omit [LE P] in
theorem Packed.wired (path : Route (Driven q pool) z.Contact e p xs)
    (h : z.Packed q pool r level xs) (mem : (i,j) ∈ xs)
    (f : ∀ k ∈ q.units, (pool k).stem ∉ (pool k).ports)
    (send : z.desk.s.g.role r = .plus) (hit : z.Contact r e)
    (depth : z.desk.s.depth (z.desk.s.g.block r) = level) :
    z.Wired (z.desk.s.g.block i) := by
  induction path generalizing r level with
  | one v =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact h.1.wired (f _ v.1.2.1) send hit depth
  | step v x p ih =>
    rcases List.mem_cons.mp mem with eq|m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact h.1.wired (f _ v.1.2.1) send hit depth
    exact ih h.2 m h.1.exit x (by rw [←h.1.address];exact h.1.rank)

end Log

namespace Thread
variable (h : Thread s b k g r m sc δ q pool e p xs)
  (a : Break s b k r g m sc δ) (lay : Inside q G b k g)
include h

omit h [LE P] in
theorem matrix :
    (s.openArm b k m δ q pool r p xs).desk.shelf.M = (retired b k m).M :=
  congrArg Shelf.M (table (s:=s) (b:=b) (m:=m) (xs:=xs) (q:=q)
    (δ:=δ) (p:=p) (r:=r) (pool:=pool)).1

omit h [LE P] in
theorem heights :
    (s.openArm b k m δ q pool r p xs).desk.s.g.h = (s.desk.bump δ).s.g.h :=
  (table (s:=s) (b:=b) (m:=m) (xs:=xs) (q:=q)
    (δ:=δ) (p:=p) (r:=r) (pool:=pool)).2.2.1

theorem routed :
    Route (Driven q pool) (s.openArm b k m δ q pool r p xs).Contact e p xs := by
  refine h.route.narrow (fun _ _ v => v) ?_
  intro i j x y _ _ bridge
  rw [Log.Contact,matrix,heights]
  exact ⟨bridge.2.imp (fun v => v.2.2) (fun v => v.2.2),bridge.1⟩

include a lay
theorem inner (faces : Faces q b.M pool) (mem : (i,j) ∈ xs) :
    let z := s.openArm b k m δ q pool r p xs
    z.Wired (z.desk.s.g.block i) := by
  have lead := (a.port h.arm).leader
  have info := h.exterior a lay (a.old.live lead.1) lead.2
  have entry : (s.openArm b k m δ q pool r p xs).Contact r e := by
    rw [Log.Contact,matrix,heights]; exact ⟨h.arm.left,h.arm.tight⟩
  exact Log.Packed.wired h.routed h.placed mem faces.apart (info.2.1.trans lead.1) entry
    (by rw [info.1];exact info.2.2.2.2.2)

omit h a lay [Field F] [IntModule P] [LE P] in
theorem climb {x y : Nat} (lt : x < y) (n : Nat) :
    x*(n+1)+n < y*(n+1) := by
  have e := Nat.mul_le_mul_right (n+1) (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul] at e
  omega

theorem outer (plus : s.desk.s.g.role i = .plus)
    (off : s.desk.s.g.block i ≠ s.desk.s.g.block (bud b.w k)) :
    let z := s.openArm b k m δ q pool r p xs
    z.Wired (z.desk.s.g.block i) := by
  let z := s.openArm b k m δ q pool r p xs
  let d := bud b.w k
  have info := h.exterior a lay (a.old.live plus) off
  dsimp only
  intro x pa
  rw [info.1,info.2.2.2.2.1] at pa
  obtain ⟨y,prev,rfl⟩ := Option.map_eq_some_iff.mp pa
  obtain ⟨py,lt,down,tie⟩ := a.current.book.parent i y plus prev
  obtain ⟨gate,pos,_⟩ := a.old.receives plus prev
  have out : s.desk.s.g.block (s.desk.s.gate (s.desk.s.g.block i)) ≠ s.desk.s.g.block d :=
    fun e => off (pos.symm.trans e)
  have addr := h.exterior a lay gate.1 out
  have neg : z.desk.s.g.role (s.desk.s.gate (s.desk.s.g.block i)) ≠ .plus :=
    fun pp => down (addr.2.1.symm.trans pp)
  rw [info.1,info.2.2.2.1,info.2.2.2.2.2,Log.Contact,matrix,heights]
  unfold Book.reroute
  split
  next yb =>
    subst y
    have step : s.desk.s.depth (s.desk.s.g.block r) < s.desk.s.depth (s.desk.s.g.block i) :=
      Nat.lt_trans (a.old.book.parent _ _ ((a.neg.single _).mpr rfl).1 a.neg.pa).2.1 lt
    rw [h.emitter.2,h.arm.weight]
    exact ⟨h.emitter.1,climb step _,neg,h.arm.right _ plus prev,tie⟩
  next away =>
    have ext : s.desk.s.g.block y ≠ s.desk.s.g.block d :=
      fun e => away ((a.neg.single _).mp ⟨py,e⟩)
    have pp := h.exterior a lay (a.old.live py) ext
    rw [pp.1,pp.2.2.2.2.2]
    exact ⟨pp.2.1.trans py, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (climb lt _),neg,
      (a.outside ext out (a.chart.axes.mem_iff.mp (a.old.live py))
        (a.chart.axes.mem_iff.mp gate.1)).mpr (a.old.links _ _ plus prev),tie⟩

#print axioms routed
#print axioms inner
#print axioms outer
end Thread
end BoardCalendar
