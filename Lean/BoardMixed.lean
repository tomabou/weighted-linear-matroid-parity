import BoardRigidity
/-!
Mixed contacts. A newly nonzero entry made by the retiring Schur
product, when tight, forces its inside endpoint to have the old bud
height. Either sender injectivity or the two-edge BR4 switch then rules
out the alleged internal corner.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildRetire RebuildMachine RebuildBorderShape
  RebuildBorder RebuildDropDual RebuildGraftDual BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
open ForestLine.Executable.Book (reroute)
variable {F P : Type} [Field F] [IntModule P] {s z : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d u v w x y : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster} {xs : Legs}

namespace Break
variable (a : Break s b k r g m sc δ)
local notation "N" => (retired b k m)
local notation "A" => (s.desk.bump δ)
local notation "D" => (bud b.w k)
include a

theorem firstPrice : (A).s.g.h r + (A).s.g.h g = 0 := by
  have z := a.neg.locates a.old a.chart m
  rw [a.map (insidePanel a.br.toExt z.1),a.map (insidePanel a.br.toExt z.2.1)]
  exact a.neg.tight a.old a.chart m

variable [Std.IsLinearOrder P] [OrderedAdd P]
theorem schurPrice (out : s.desk.s.g.block y ≠ s.desk.s.g.block D)
    (hit : Touch (N).M y i) (no : ¬ Touch b.M y i)
    (price : (A).s.g.h y + (A).s.g.h i = 0) :
    (A).s.g.h i = (A).s.g.h D ∧ Touch b.M (tip b.w k) i := by
  obtain ⟨d,t⟩ := a.byBud out hit no
  have min := a.tipLower t
  have max := a.budLower d
  obtain ⟨my,mi⟩ := a.axisTouch hit
  have md := a.chart.axes.mem_iff.mp (a.old.live ((a.neg.single _).mpr rfl).1)
  rw [←a.map (insidePanel a.br.toExt mi),←a.map md] at min
  rw [←a.map (insidePanel a.br.toExt my),←a.map md] at max
  exact ⟨by grind only,t⟩
end Break

namespace Thread
variable (h : Thread s b k g r m sc δ q pool e p xs)
  (a : Break s b k r g m sc δ) (lay : Inside q G b k g)
  (seq : Along q G pool g e p xs)
local notation "Z" => (s.openArm b k m δ q pool r p xs)
local notation "N" => (retired b k m)
local notation "A" => (s.desk.bump δ)
local notation "D" => (bud b.w k)
include a lay

theorem aligned (mi : i ∈ q.cells) : (Z).desk.s.g.block i = s.offset+q.key i := by
  obtain ⟨ci,si⟩ := lay.reach _ mi
  rw [status,ite_eq_left (a.neg.block _ ci si)]

theorem distinct (mi : i ∈ q.cells) (mj : j ∈ q.cells)
    (far : (Z).desk.s.g.block i ≠ (Z).desk.s.g.block j) : q.key i ≠ q.key j := by
  rw [aligned a lay mi,aligned a lay mj] at far
  exact fun eq => far (congrArg (s.offset+·) eq)

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
include h seq

theorem entryInner (ready : Partial (Z).desk sc)
    (edge : q.Join G u i) (plus : (Z).desk.s.g.role u = .plus)
    (fee : (A).s.g.h r + (A).s.g.h u = 0) (hit : Touch (N).M r u) : False := by
  obtain ⟨mu,_,ng,_,_,it,eq,_⟩ := edge
  obtain ⟨ci,si⟩ := lay.reach _ mu
  have ne : u ≠ g := fun e => ng (e.trans lay.gate.symm)
  have same : BoardHeight.h b u = BoardHeight.h b g := by
    have live := (a.neg.locates a.old a.chart m).2.1
    rw [←a.map ci,←a.map (insidePanel a.br.toExt live)]
    have := a.firstPrice
    grind only
  have no := a.neg.noOther a.old a.chart m ci si ne same
  have bit := (a.schurPrice (a.neg.parent a.old).2 hit no fee).1
  have lower := ready.unique u p plus h.emitter.1
    (by rw [heights];exact bit.trans h.arm.weight.symm)
  rcases seq.2 with ⟨_,stop⟩|⟨_,entry⟩
  · have last : ParityBR.stays q.cells (· = q.g) q.t := ⟨lay.layout.tip,lay.layout.apart.symm⟩
    rw [lower,stop,lay.layout.matching.inv _ last] at eq
    exact it eq.symm
  exact ne (lower.trans entry)

theorem innerRemote (ready : Partial (Z).desk sc) (rig : Rigid q G b)
    (guards : RebuildGateGeometry.GateRule b.w b.M k)
    (edge : q.Join G u i) (ext : Exterior s D y j δ)
    (plus : (Z).desk.s.g.role u = .plus)
    (neg : (Z).desk.s.g.role i ≠ .plus)
    (far : (Z).desk.s.g.block u ≠ (Z).desk.s.g.block (reroute D p y))
    (fee : (A).s.g.h u + (A).s.g.h (reroute D p y) = 0)
    (cost : (A).s.g.h i + (A).s.g.h j = 0)
    (hit : Touch (N).M u (reroute D p y)) (gates : Touch (N).M i j) : False := by
  obtain ⟨off,mj,sy,tie⟩ := ext
  obtain ⟨mi,ii⟩ := lay.reach _ edge.2.1
  have lower := a.neg.toFace.minus a.old a.chart m ii mi
  have center := a.neg.block _ mi ii
  have no := a.noOld mj lower (fun eq => off (eq.trans center))
    (by rw [AddCommMonoid.add_comm];exact cost)
  obtain ⟨same,via⟩ := a.schurPrice off gates.symm no (by
    rw [AddCommMonoid.add_comm];exact cost)
  have old : y = D := a.current.injectivePrice _ _ sy ((a.neg.single _).mpr rfl).1 (by grind only)
  subst y
  simp only [reroute,↓reduceIte] at far fee hit
  rcases seq.2 with ⟨_,last⟩|⟨_,entry⟩
  · have mt : p ∈ q.cells := by
      rw [last]
      exact (lay.layout.matching.maps _ ⟨lay.layout.tip,lay.layout.apart.symm⟩).1
    exact a.noLast lay rig guards edge last (fun e => neg (e.symm ▸ h.emitter.1))
      (distinct a lay edge.1 mt far) fee (same.trans h.arm.weight.symm) hit via
  have eq : u = r := ready.unique _ _ plus (h.starts a lay) (by
    rw [heights]
    have := a.firstPrice
    rw [entry] at fee
    grind only)
  have outside := (a.neg.parent a.old).2
  obtain ⟨panel,inside⟩ := lay.reach _ edge.1
  exact outside (eq ▸ a.neg.block _ panel inside)

#print axioms entryInner
#print axioms innerRemote
end Thread
end BoardCalendar
