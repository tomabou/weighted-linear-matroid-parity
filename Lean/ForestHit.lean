import ForestMotionLoop

/-!
Test genuine exterior tight contacts on the entire normalized panel.
A contact involving a positive nonsender would have to touch a hidden
tip or gate from outside its unit, which the pivot rules prohibit.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard ParityClipRay ForestLine.Executable
variable {F P : Type} {u : Input F P}

namespace Executable
variable [IntModule P] [Field F] [DecidableEq F] [DecidableEq P]

def edgeNow (g : Frame Nat (Option Nat) (Lex P)) (M : Nat → Nat → F) (e : Nat × Nat) :=
  let i := e.1
  let j := e.2
  decide (g.block i ≠ g.block j ∧
    ((g.role i = .plus ∧ g.role j = .plus) ∨
     (g.role i = .plus ∧ g.role j = .idle) ∨
     (g.role i = .idle ∧ g.role j = .plus)) ∧ g.h i + g.h j = 0 ∧ M i j ≠ 0)

def direct (g : Frame Nat (Option Nat) (Lex P)) (e : Nat × Nat) :=
  if g.role e.1 = .plus then e else (e.2,e.1)

def probe (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P)
    (c : Choice) (s : Pulse P) : Option (Nat × Nat) :=
  let g := c.frameAt u t s.R s.L s.h
  let pairs := Clock.panel (c.rows u t) (c.cols u t)
  (pairs.find? (edgeNow g (c.table u t z))).map (direct g)

theorem edgeIff (g : Frame Nat (Option Nat) (Lex P)) (M : Nat → Nat → F) (i j : Nat) :
    edgeNow g M (i,j) = true ↔ Outside g i j ∧ Converging g i j ∧
      g.h i + g.h j = 0 ∧ M i j ≠ 0 := by
  rw [edgeNow,decide_eq_true_eq]
  rfl
#print axioms edgeIff

end Executable

namespace Post
variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {x y : Nat} {q : Post w}
  {c : Choice} {s : Pulse P}

structure Hit (q : Post w) (s : Pulse P) (i j : Nat) : Prop where
  different : q.between i j
  live : i ∈ s.R
  target : j ∈ s.R ∨ j/2 ∈ s.L
  height : s.h i + s.h j = 0
  tight : (q.marketGraph s).edge i j

theorem quiet (v : ParityPriceEvent.Valid u sc t) (h : Readout c q) :
    probe u t z c s = none ↔ ParityGuard.Closed (q.view s) q.table := by
  rw [probe]
  rw [current h,h.table,h.rows,h.cols,Option.map_eq_none_iff,List.find?_eq_none]
  constructor
  · intro all i j d a eq
    apply Classical.byContradiction
    intro nz
    obtain ⟨hi,hj⟩ := q.allSupport v _ _ nz
    exact all (i,j) (List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩)
      ((edgeIff _ _ _ _).mpr ⟨d,a,eq,nz⟩)
  rintro cl ⟨i,j⟩ _ yes
  obtain ⟨d,a,eq,nz⟩ := (edgeIff _ _ _ _).mp yes
  exact nz (cl i j d a eq)

#print axioms quiet

namespace Pattern
variable {R : Nat → Prop} {L : List Nat}

theorem free (p : q.Pattern R L) (v : ParityPriceEvent.Valid u sc t)
    (px : q.positive R x) (d : q.between x y) (e : Touch q.table x y) :
    x/2 ∈ ids u := by
  rcases px with sx|ix|⟨np,rfl⟩
  · exact (p.axes _ sx).1
  · exact (q.reached _ ix).1
  exact (d.2 ⟨.inr ⟨np,.inl rfl⟩,q.outsideTip v np e⟩).elim

theorem sends (p : q.Pattern R L) (v : ParityPriceEvent.Valid u sc t)
    (px : q.positive R x) (hy : y/2 ∈ ids u)
    (d : q.between x y) (e : Touch q.table x y) : R x := by
  rcases px with sx|ix|⟨np,rfl⟩
  · exact sx
  · exact p.keep _ (.inl ((q.exactLive _).mpr ⟨ix,fun pg =>
      q.hiddenGate v pg hy (fun h => d.2 ⟨.inl ix,.inl h⟩) e.symm⟩))
  exact (d.2 ⟨.inr ⟨np,.inl rfl⟩,q.outsideTip v np e⟩).elim
#print axioms free
#print axioms sends

end Pattern

namespace Market
variable (m : q.Market s)
include m

theorem contact (v : ParityPriceEvent.Valid u sc t) (d : q.between x y)
    (px : (q.view s).role x = .plus)
    (py : (q.view s).role y = .plus ∨ (q.view s).role y = .idle)
    (eq : s.h x + s.h y = 0) (e : Touch q.table x y) : q.Hit s x y := by
  have a := (q.plusAt (R:=send s) (L:=s.L)).mp px
  have b : q.positive (send s) y ∨ y/2 ∈ s.L :=
    py.imp (q.plusAt (R:=send s) (L:=s.L)).mp (q.idleAt (R:=send s) (L:=s.L))
  have rev : q.between y x := ⟨d.1.symm,fun v => d.2 v.symm⟩
  have hx := m.pattern.free v a d e
  have hy := b.elim (fun p => m.pattern.free v p rev e.symm) (fun h => (m.pattern.idle _ h).1)
  have r : y ∈ s.R ∨ y/2 ∈ s.L :=
    b.imp_left (fun p => m.pattern.sends v p hx rev e.symm)
  refine ⟨d,m.pattern.sends v a hy d e,r,eq,e,?_⟩
  have g := m.geometry d
  grind

theorem found (v : ParityPriceEvent.Valid u sc t) (h : Readout c q)
    (e : probe u t z c s = some (x,y)) : q.Hit s x y := by
  rw [probe] at e
  rw [current h,h.table,Option.map_eq_some_iff] at e
  obtain ⟨⟨i,j⟩,hit,which⟩ := e
  obtain ⟨d,a,eq,nz⟩ := (edgeIff _ _ i j).mp (List.find?_some hit)
  have diff := (q.separate (R:=send s) (L:=s.L)).mp d
  change (if (q.view s).role i = .plus then (i,j) else (j,i)) = (x,y) at which
  rcases a with ⟨p,r⟩|⟨p,r⟩|⟨p,r⟩
  · rw [ite_eq_left p] at which
    cases which
    exact m.contact v diff p (.inl r) eq (.inl nz)
  · rw [ite_eq_left p] at which
    cases which
    exact m.contact v diff p (.inr r) eq (.inl nz)
  rw [ite_eq_right (by rw [p]; decide)] at which
  cases which
  exact m.contact v ⟨diff.1.symm,fun h => diff.2 h.symm⟩ r (.inr p)
    (by rw [AddCommMonoid.add_comm]; exact eq) (.inr nz)
#print axioms contact
#print axioms found

end Market
end Post
end ForestLine
