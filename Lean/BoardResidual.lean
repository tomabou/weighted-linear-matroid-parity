import BoardOpenFee
import ForestRetiredCorner
/-!
The only possible overlapping two-parent corner after opening one
normal pair occurs when an actual old bud child meets the new entry
at a direct tie. A pre-tick minus/minus argument excludes every old
off-diagonal contact. The residual determinant, not a generic
no-cancellation assumption, resolves the simultaneous event.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  ParityBud RebuildGeometry RebuildLive RebuildBorderShape RebuildRetire
  RebuildBorder
open ForestLine (Touch)
open RebuildMove (bud tip)
open ForestLine.Executable.Book (reroute)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k x g r e p y z : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P}

def SafeChoice (b : RebuildLive.State F (Lex P)) (k r g e p : Nat) (m : k ∈ b.w.keys) :=
  e = g ∨ ¬Touch (retired b k m).M r p

omit [IntModule P] [LE P] in
theorem orientSafe [DecidableEq F] :
    let z := orient b k r g j m
    SafeChoice b k r g z.1 z.2 m := by
  unfold orient
  dsimp only
  split
  · exact .inl rfl
  next off => exact .inr off

namespace Break
variable (a : Break s b k r g m sc δ)
include a
variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem noOld (mi : s.desk.s.g.role i = .minus) (mj : s.desk.s.g.role j = .minus)
    (off : s.desk.s.g.block i ≠ s.desk.s.g.block j)
    (eq : (s.desk.bump δ).s.g.h i + (s.desk.bump δ).s.g.h j = 0) :
    ¬Touch b.M i j := by
  rw [←a.chart.matrix]
  exact separated (a:=s.desk) a.old a.pos mi mj off eq

theorem noOutside (mi : s.desk.s.g.role i = .minus) (mj : s.desk.s.g.role j = .minus)
    (off : s.desk.s.g.block i ≠ s.desk.s.g.block j)
    (oi : s.desk.s.g.block i ≠ s.desk.s.g.block (bud b.w k))
    (oj : s.desk.s.g.block j ≠ s.desk.s.g.block (bud b.w k))
    (eq : (s.desk.bump δ).s.g.h i + (s.desk.bump δ).s.g.h j = 0) :
    ¬Touch (retired b k m).M i j := by
  intro hit
  obtain ⟨li,lj⟩ := a.axisTouch hit
  have old := (a.outside oi oj (insidePanel a.br.toExt li)
    (insidePanel a.br.toExt lj)).mp hit
  exact a.noOld mi mj off eq (a.chart.matrix ▸ old)

variable [LT P] [Std.LawfulOrderLT P]
variable (u : Relay s b k r e p m δ)
include u

theorem coincident (oz : s.desk.s.g.block z ≠ s.desk.s.g.block (bud b.w k))
    (mz : s.desk.s.g.role z = .minus) (sy : s.desk.s.g.role y = .plus)
    (parent : (s.desk.bump δ).s.g.h y + (s.desk.bump δ).s.g.h z = 0)
    (meet : (s.desk.bump δ).s.g.h r + (s.desk.bump δ).s.g.h y = 0)
    (arc : Touch (retired b k m).M e z) :
    y = bud b.w k ∧ Touch b.M (bud b.w k) z ∧ ¬Touch b.M e z := by
  have same := u.tight
  have my := a.neg.toFace.minus a.old a.chart m u.source (insidePanel a.br.toExt u.entry)
  have off : s.desk.s.g.block e ≠ s.desk.s.g.block z :=
    fun t => oz (t.symm.trans (a.port u).input)
  have no := a.noOld my mz off (by grind only)
  obtain ⟨h,t⟩ := a.byBud oz arc.symm (fun e => no e.symm)
  refine ⟨?_,h.symm,no⟩
  have top := a.tipLower t
  have low := a.budLower h
  have me := insidePanel a.br.toExt u.entry
  have md := a.chart.axes.mem_iff.mp (a.old.live ((a.neg.single _).mpr rfl).1)
  have mc := insidePanel a.br.toExt (a.axisTouch arc).2
  rw [←a.map me,←a.map md] at top
  rw [←a.map md,←a.map mc] at low
  exact a.current.injectivePrice y _ sy ((a.neg.single _).mpr rfl).1 (by grind only)

theorem cornerStep (pick : SafeChoice b k r g e p m)
    (oz : s.desk.s.g.block z ≠ s.desk.s.g.block (bud b.w k))
    (mz : s.desk.s.g.role z = .minus) (sy : s.desk.s.g.role y = .plus)
    (parent : (s.desk.bump δ).s.g.h y + (s.desk.bump δ).s.g.h z = 0)
    (meet : (s.desk.bump δ).s.g.h r + (s.desk.bump δ).s.g.h y = 0)
    (arc : Touch (retired b k m).M e z)
    (pp : Touch (retired b k m).M r (reroute (bud b.w k) p y)) :
    let N := (retired b k m).M
    cross N r e * cross N (reroute (bud b.w k) p y) z ≠
      cross N r (reroute (bud b.w k) p y) * cross N e z := by
  obtain ⟨eq,dz,no⟩ := a.coincident u oz mz sy parent meet arc
  subst y
  simp only [reroute,↓reduceIte] at pp ⊢
  have orientation := pick.resolve_right (fun h => h pp)
  subst e
  have eq : BoardHeight.h b p = BoardHeight.h b g := by
    rw [←a.map (insidePanel a.br.toExt u.exit),←a.map (insidePanel a.br.toExt u.entry)]
    have := u.weight
    have := u.tight
    grind only
  have old := a.neg.noOther a.old a.chart m (insidePanel a.br.toExt u.exit)
    u.target u.distinct.symm eq
  have parentArc := (a.byBud (a.neg.parent a.old).2 pp old).1
  have raw : Touch b.M r g := by
    rw [←a.chart.matrix]; exact a.neg.reaches a.old
  have close : ¬Touch b.M p z := a.noOld
    (a.neg.toFace.minus a.old a.chart m u.target (insidePanel a.br.toExt u.exit)) mz
    (fun t => oz (t.symm.trans (a.port u).output)) (by rw [u.weight]; exact parent)
  exact retiredCorner a.chart a.old.sparse a.br (a.axisTouch pp).1 u.entry u.exit
    (a.axisTouch arc).2 parentArc u.pivot dz raw old no close

#print axioms noOutside
#print axioms coincident
#print axioms cornerStep
end Break
end BoardCalendar
