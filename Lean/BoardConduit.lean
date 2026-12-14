import BoardClash
/-!
The ordered itinerary itself supplies the correct fork, including the
stationary left arm. The same unused labels work before and after the
structural detour, whether the residual contact exists or not.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  RebuildGeometry RebuildLive RebuildRetire RebuildMachine RebuildBorderShape
  RebuildBorder RebuildDropDual RebuildGraftDual BoardWalk
  ParitySenderTrack ParityGrowthFork ParityUnits
open RebuildMove (bud tip)
variable {F P : Type} [Field F] [IntModule P] {s z : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d u level l x y : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster} {xs : Legs}

def conduit (r : Nat) (xs : Legs) : Cutout := ⟨r,r,[],xs.map Prod.snd⟩

omit [Field F] [IntModule P] [LE P] in
theorem Log.Packed.arm {arc : Nat → Nat → Prop}
    (rt : Route (Driven q pool) arc e p xs)
    (h : z.Packed q pool r level xs) (w : Units z.desk.s.g Nat) (prev : w.prev = z.desk.s.prev) :
    Way w r (xs.map Prod.snd) p := by
  induction rt generalizing level r with
  | one =>
    exact .next h.1.exit (by rw [prev,←h.1.address]; exact h.1.parent) (.last h.1.exit)
  | step _ _ _ ih =>
    exact .next h.1.exit (by rw [prev,←h.1.address]; exact h.1.parent) (ih h.2)

omit [Field F] [IntModule P] [LE P] in
theorem Log.keepFresh (off : i ∉ z.desk.shelf.axes) (old : z.used i = false) :
    (Log.cascade q pool z r xs).used i = false := by
  induction xs generalizing z r with
  | nil => exact old
  | cons w tail ih =>
    obtain ⟨x,y⟩ := w
    apply ih (z:=z.wake (pool (q.key x)) r x) (r:=y) off
    change (z.used i || decide (i ∈ z.desk.shelf.axes)) = false
    rw [old,decide_eq_false off]
    rfl

namespace Thread
variable (h : Thread s b k g r m sc δ q pool e p xs)
  (a : Break s b k r g m sc δ) (lay : Inside q G b k g)
local notation "Z" => (s.openArm b k m δ q pool r p xs)
include a

theorem spare (off : i ∉ s.desk.shelf.axes) (old : s.used i = false) :
    i ∉ (Z).desk.shelf.axes ∧ (Z).used i = false := by
  have out : i ∉ (Z).desk.shelf.axes := fun hi => off (a.chart.axes.mem_iff.mpr
    (insidePanel a.br.toExt ((axes a).mem_iff.mp hi)))
  refine ⟨out,?_⟩
  unfold Log.openArm at out ⊢
  rw [(Log.chart (s:=s.spread b k m δ q p xs.length) (r:=r)
    (q:=q) (pool:=pool) (xs:=xs)).1] at out
  apply Log.keepFresh out
  change (s.used i || decide (i ∈ s.desk.shelf.axes)) = false
  rw [old,decide_eq_false off]
  rfl

theorem free (before : s.FreePair t d) : (Z).FreePair t d := by
  obtain ⟨ot,od,diff,ut,ud⟩ := before
  have ⟨outer,tfree⟩ := spare (q:=q) (pool:=pool) (p:=p) (xs:=xs) a ot ut
  have ⟨other,dfree⟩ := spare (q:=q) (pool:=pool) (p:=p) (xs:=xs) a od ud
  exact ⟨outer,other,diff,tfree,dfree⟩

include h lay
variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
theorem fork (v : (Z).desk.Unsealed sc) : Fork v.family r p (conduit r xs) :=
  branch (.last (h.starts a lay)) (Log.Packed.arm h.route h.placed v.family rfl)
    rfl (h.outside a lay) (by simp)

#print axioms Log.Packed.arm
#print axioms free
#print axioms fork
end Thread
end BoardCalendar
