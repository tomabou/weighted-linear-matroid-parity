import BoardInside
/-!
The route's first and last legs, and every intermediate leg, activate
actual roster entries. The only roster facts are base/port separation,
coverage of inherited gate g (BR3), and coverage of off-unit nonzero
entries on the old chart (BR1). In particular the matched neighbor is
proved to be outside the unit, not merely outside its odd slot.
-/
namespace BoardWalk.Route
variable {valid hit : Nat → Nat → Prop} {x y g w : Nat} {xs : Legs}

theorem incoming (r : Route valid hit g w xs) (m : (x,y) ∈ xs) :
    x = g ∨ ∃ v, hit v x := by
  induction r with
  | one v => exact .inl (Prod.mk.inj (List.mem_singleton.mp m)).1
  | step v edge _ ih =>
    rcases List.mem_cons.mp m with eq|old
    · exact .inl (Prod.mk.inj eq).1
    rcases ih old with e|p
    · exact .inr ⟨_,e.symm ▸ edge⟩
    exact .inr p

theorem outgoing (r : Route valid hit g w xs) (m : (x,y) ∈ xs) :
    y = w ∨ ∃ v, hit y v := by
  induction r with
  | one v => exact .inl (Prod.mk.inj (List.mem_singleton.mp m)).2
  | step v edge _ ih =>
    rcases List.mem_cons.mp m with eq|old
    · exact .inr ⟨_,(Prod.mk.inj eq).2.symm ▸ edge⟩
    exact ih old

theorem strengthen {other : Nat → Nat → Prop} (r : Route valid hit g w xs)
    (p : ∀ i j, (i,j) ∈ xs → valid i j → other i j) :
    Route other hit g w xs := by
  induction r with
  | one v => exact .one (p _ _ List.mem_cons_self v)
  | step v edge _ ih =>
    exact .step (p _ _ List.mem_cons_self v) edge
      (ih (fun i j m => p i j (List.mem_cons_of_mem _ m)))

end BoardWalk.Route

namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildRetire RebuildMachine BoardWalk
open ForestLine (Touch)
open RebuildMove (bud tip)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster}

structure Faces (q : Tiles) (M : Nat → Nat → F) (pool : Nat → Roster) : Prop where
  stem : ∀ z ∈ q.units, (pool z).stem = q.base z
  apart : ∀ z ∈ q.units, (pool z).stem ∉ (pool z).ports
  inherited : ∀ z ∈ q.units, q.g ∈ q.slot z → q.g ∈ (pool z).ports
  wall : ∀ z ∈ q.units, ∀ i ∈ q.slot z, ∀ j ∈ q.cells,
    j = q.t ∨ q.key j ≠ z → Touch M i j → i ∈ (pool z).ports

def Driven (q : Tiles) (pool : Nat → Roster) (i j : Nat) :=
  q.Across i j ∧
  ((i = (pool (q.key i)).stem ∧ j ∈ (pool (q.key i)).ports) ∨
   (i ∈ (pool (q.key i)).ports ∧ j = (pool (q.key i)).stem))

omit [Field F] [IntModule P] [LE P] in
theorem Driven.swap (v : Driven q pool i j) : Driven q pool j i := by
  refine ⟨v.1.swap,?_⟩
  rw [v.1.1]
  exact v.2.elim (fun t => .inr ⟨t.2,t.1⟩) (fun t => .inl ⟨t.2,t.1⟩)

omit [Field F] [IntModule P] [LE P] in
theorem Driven.release (v : Driven q pool i j) (apart : (pool (q.key i)).stem ∉
    (pool (q.key i)).ports) : (pool (q.key i)).site i ∧ (pool (q.key i)).send i j := by
  rcases v.2 with ⟨hi,hj⟩|⟨hi,hj⟩
  · exact ⟨.inl hi,by rw [Roster.send,ite_eq_left hi]; exact hj⟩
  have ne : i ≠ (pool (q.key i)).stem := fun e => apart (e ▸ hi)
  exact ⟨.inr hi,by rw [Roster.send,ite_eq_right ne];exact hj⟩

namespace Inside
variable (u : Inside q G b k g) (f : Faces q b.M pool)
include u f

omit [LE P] in
theorem entered :
    Route (Driven q pool) (q.Join G) q.g (q.mate q.t) q.run := by
  have c := u.layout
  have rr := c.route.1
  refine rr.strengthen (fun i j mem path => ⟨path,?_⟩)
  obtain ⟨same,k0,choice⟩ := path
  rw [f.stem _ k0]
  rcases choice with ⟨ib,jp⟩|⟨ip,jb⟩
  · refine .inl ⟨ib,?_⟩
    have mj : j ∈ q.slot (q.key i) := jp.symm ▸ (c.point k0).1
    rcases rr.outgoing mem with eq|⟨y,h⟩
    · have d : ParityBR.stays q.cells (· = q.g) q.t := ⟨c.tip,c.apart.symm⟩
      have hit := (u.tie _ _ (c.matching.edge q.t d)).1
      rw [←eq] at hit
      exact f.wall _ k0 _ mj _ c.tip (.inl rfl) hit.symm
    obtain ⟨_,my,_,_,_,_,_,_,ne,tie,_⟩ := h
    exact f.wall _ k0 _ mj _ my (.inr (fun e => ne (same.trans e.symm))) (u.tie _ _ tie).1
  refine .inr ⟨?_,jb⟩
  have mi : i ∈ q.slot (q.key i) := by rw [ip];simpa only [(c.portKey k0).2.2.1] using (c.point k0).1
  rcases rr.incoming mem with eq|⟨y,h⟩
  · subst i
    exact f.inherited _ k0 mi
  obtain ⟨my,_,_,_,_,_,_,_,ne,_,tie⟩ := h
  exact f.wall _ k0 _ mi _ my (.inr ne) (u.tie _ _ tie).1

omit [LE P] in
theorem turned :
    Route (Driven q pool) (q.Join G) (q.mate q.t) q.g (Route.flipped q.run) :=
  (u.entered f).reverse (fun _ _ v => v.swap) (fun _ _ h => h.swap)
end Inside

def itinerary [DecidableEq F] (q : Tiles) (b : RebuildLive.State F (Lex P))
    (k g r : Nat) (m : k ∈ b.w.keys) :=
  let z := retired b k m
  if z.M r g ≠ 0 ∨ z.M g r ≠ 0 then q.run else Route.flipped q.run

namespace Break
variable (a : Break s b k r g m sc δ)
include a

theorem ordered [DecidableEq F] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
    (guards : RebuildGateGeometry.GateRule b.w b.M k) (u : Inside q G b k g) (f : Faces q b.M pool) :
    let z := orient b k r g (q.mate q.t) m
    let path := itinerary q b k g r m
    Relay s b k r z.1 z.2 m δ ∧ SafeChoice b k r g z.1 z.2 m ∧
      Route (Driven q pool) (Bridge s b k m δ) z.1 z.2 path ∧
      (keys q.key path).Nodup ∧ path.length ≤ q.units.length := by
  refine ⟨a.orientOk u.exit,orientSafe,?_⟩
  unfold orient itinerary
  dsimp only
  split
  · have pat := u.entered f
    rw [u.gate] at pat
    exact ⟨pat.narrow (fun _ _ v => v) (fun _ _ _ _ _ _ h => a.join guards u h),
      u.layout.route.2⟩
  · have pat := u.turned f
    rw [u.gate] at pat
    exact ⟨pat.narrow (fun _ _ v => v) (fun _ _ _ _ _ _ h => a.join guards u h),
      u.layout.reversed.2⟩

#print axioms ordered
end Break
end BoardCalendar
