import BoardPairReturn
/-!
No orientation, live endpoint, old-child transfer map, post-Schur
protection or fresh-name condition on an intermediate desk is assumed.
A balanced BR waiting minor and a single exposed real line uniquely
identify the mate. The output can be obtained from the old paid
table by two undirected support tests and a price equality.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildBorderShape RebuildRetire
  RebuildBorder RebuildGraftDual RebuildDropDual
open RebuildMove (bud tip)
open ForestLine.Executable.Desk.Unsealed (directCut)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P}

def Bare (b : RebuildLive.State F (Lex P)) (k g : Nat) :=
  ∀ j ∈ b.w.panel, b.w.S k j = true → j ≠ tip b.w k → j ≠ g → j = ForestLine.mate g

def Log.FreePair (s : Log F P) (t d : Nat) :=
  t ∉ s.desk.shelf.axes ∧ d ∉ s.desk.shelf.axes ∧ t ≠ d ∧ s.used t = false ∧ s.used d = false

def Log.bare [DecidableEq F] [DecidableEq P] (s : Log F P)
    (b : RebuildLive.State F (Lex P)) (k g r : Nat)
    (m : k ∈ b.w.keys) (δ : Lex P) (t d : Nat) :=
  let q := orient b k r g (ForestLine.mate g) m
  s.returnPair b k m q.1 q.2 r δ t d

namespace Break
variable (a : Break s b k r g m sc δ)
include a
theorem newAxis (outside : i ∉ s.desk.shelf.axes) :
    i ∉ (openOne s b k m e p δ).shelf.axes :=
  fun hi => outside (a.chart.axes.mem_iff.mpr
    (insidePanel a.br.toExt (a.axes.mem_iff.mp hi)))

theorem unused (outside : i ∉ s.desk.shelf.axes) (fresh : s.used i = false) :
    (s.patch b k m e p r δ).used i = false := by
  change ((s.used i || decide (i ∈ s.desk.shelf.axes)) ||
    decide (i ∈ (openOne s b k m e p δ).shelf.axes)) = false
  rw [fresh,decide_eq_false outside,decide_eq_false (a.newAxis outside)]
  rfl

variable [Std.IsLinearOrder P] [OrderedAdd P]
theorem paired (wait : Waiting b k g) (one : Bare b k g) :
    TipEdge b k g (ForestLine.mate g) := by
  obtain ⟨y, edge⟩ := tipWitness a.valid wait
  rw [←one y edge.1 edge.2.1 edge.2.2.1 edge.2.2.2.1]
  exact edge

variable [LT P] [Std.LawfulOrderLT P] [DecidableEq P] [DecidableEq F]
theorem selected (edge : TipEdge b k g j)
    (co : Coherent b.w b.cs) (sealOK : Seal b k)
    (names : s.FreePair t d) :
    let q := orient b k r g j m
    let z := s.returnPair b k m q.1 q.2 r δ t d
    History sc (s.tick δ) z ∧ z.desk.LiveState sc := by
  obtain ⟨nt,nd,diff,ut,ud⟩ := names
  exact a.returned (a.orientOk edge) orientSafe co sealOK
    ⟨a.newAxis nt,a.newAxis nd,diff⟩ (a.unused nt ut) (a.unused nd ud)

theorem bare (wait : Waiting b k g) (one : Bare b k g)
    (co : Coherent b.w b.cs) (sealOK : Seal b k)
    (names : s.FreePair t d) :
    let z := s.bare b k g r m δ t d
    History sc (s.tick δ) z ∧ z.desk.LiveState sc :=
  a.selected (a.paired wait one) co sealOK names

#print axioms paired
#print axioms selected
#print axioms bare
end Break
end BoardCalendar
