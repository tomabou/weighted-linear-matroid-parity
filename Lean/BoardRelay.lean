import BoardReentry
import BoardShadowTime
/-!
Resolved endpoints of a retiring aperture. The selector asks one
undirected support question on the actual masked Schur chart. It chooses
the old route in forward or reverse order and proves all parent and
child incidences at their new prices, including a simultaneous tie.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildBorderShape RebuildRetire
  RebuildBorder
open ForestLine (Touch)
open RebuildMove (bud tip)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k x g r e p : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P}

structure Break (s : Log F P) (b : RebuildLive.State F (Lex P)) (k r g : Nat)
    (m : k ∈ b.w.keys) (sc : Scalars P) (δ : Lex P) : Prop where
  old : s.desk.LiveState sc
  current : (s.desk.bump δ).LiveState sc
  pos : 0 < δ
  chart : Displays (s.tick δ) b
  neg : Negative s b k r g sc
  valid : RebuildPrices.Feasible b.w b.cs b.M b.p
  br : Border (retired b k m) b k
  part : (ends b.w.G).Perm (s.desk.shelf.B ++ s.desk.shelf.N)

structure Relay (s : Log F P) (b : RebuildLive.State F (Lex P)) (k r e p : Nat)
    (m : k ∈ b.w.keys) (δ : Lex P) : Prop where
  entry : e ∈ (retired b k m).w.panel
  exit : p ∈ (retired b k m).w.panel
  source : b.w.S k e = true
  target : b.w.S k p = true
  distinct : e ≠ p
  left : Touch (retired b k m).M r e
  tight : (s.desk.bump δ).s.g.h r + (s.desk.bump δ).s.g.h e = 0
  weight : (s.desk.bump δ).s.g.h p = (s.desk.bump δ).s.g.h (bud b.w k)
  pivot : Touch b.M (tip b.w k) p
  right : ∀ x, s.desk.s.g.role x = .plus →
    s.desk.s.prev (s.desk.s.g.block x) = some (bud b.w k) →
    Touch (retired b k m).M p (s.desk.s.gate (s.desk.s.g.block x))

def orient [DecidableEq F] (b : RebuildLive.State F (Lex P)) (k r g j : Nat)
    (m : k ∈ b.w.keys) : Nat × Nat :=
  let q := retired b k m
  if q.M r g ≠ 0 ∨ q.M g r ≠ 0 then (g,j) else (j,g)

namespace Break
variable (a : Break s b k r g m sc δ)
include a

theorem map (hi : i ∈ b.w.panel) : (s.desk.bump δ).s.g.h i = BoardHeight.h b i :=
  a.chart.height i hi

theorem toBud (edge : TipEdge b k g j) :
    (s.desk.bump δ).s.g.h j = (s.desk.bump δ).s.g.h (bud b.w k) :=
  rightPrice a.chart a.neg.toFace a.br edge

theorem source (eq : BoardHeight.h b e = BoardHeight.h b g) (live : e ∈ b.w.panel) :
    (s.desk.bump δ).s.g.h r + (s.desk.bump δ).s.g.h e = 0 := by
  have ext := (a.neg.locates a.old a.chart m).1
  rw [a.map (insidePanel a.br.toExt ext),a.map live,eq]
  exact a.neg.tight a.old a.chart m

variable [Std.IsLinearOrder P] [OrderedAdd P]
theorem forward (edge : TipEdge b k g j) (hit : Touch (retired b k m).M r g) :
    Relay s b k r g j m δ := by
  obtain ⟨_,hg,_⟩ := a.neg.locates a.old a.chart m
  have keep := survives m edge.1 edge.2.1 edge.2.2.1
  refine ⟨hg,keep,a.neg.inside,edge.2.1,edge.2.2.2.1.symm,hit,
    a.source rfl (insidePanel a.br.toExt hg),a.toBud edge,edge.2.2.2.2.1,?_⟩
  intro x sx pa
  exact (edge.redirect a.neg.toFace a.old a.pos a.chart a.br sx pa).1

variable [LT P] [Std.LawfulOrderLT P]
theorem backward (edge : TipEdge b k g j) (miss : ¬Touch (retired b k m).M r g) :
    Relay s b k r j g m δ := by
  obtain ⟨_,hg,_⟩ := a.neg.locates a.old a.chart m
  have keep := survives m edge.1 edge.2.1 edge.2.2.1
  obtain ⟨hit,eq,gate,tag⟩ := a.neg.switch a.old a.chart a.valid a.br edge miss
  have live := insidePanel a.br.toExt hg
  have hp : (s.desk.bump δ).s.g.h g = (s.desk.bump δ).s.g.h (bud b.w k) := by
    rw [←a.toBud edge,a.map live,a.map edge.1,eq]
  refine ⟨keep,hg,edge.2.1,a.neg.inside,edge.2.2.2.1,hit,
    a.source eq edge.1,hp,gate,?_⟩
  intro x sx pa
  rw [←a.chart.matrix] at gate
  exact (child a.old a.pos a.chart a.br sx pa
    (a.neg.toFace.keepGate a.old a.chart m sx pa) hg gate
    (a.neg.toFace.minus a.old a.chart m a.neg.inside live)
    (a.neg.block g live a.neg.inside) hp).1

theorem orientOk [DecidableEq F] (edge : TipEdge b k g j) :
    let z := orient b k r g j m
    Relay s b k r z.1 z.2 m δ := by
  unfold orient
  dsimp only
  split
  next hit => exact a.forward edge hit
  next miss => exact a.backward edge miss

#print axioms forward
#print axioms backward
#print axioms orientOk
end Break
end BoardCalendar
