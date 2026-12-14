import PortRecordSenders

/-! All four input intervals come from the decoded immutable slot
bank. This is also where the abstract sample ordering is tied to
the encoder's first physical array. -/
namespace PortRecordStart
open Lean.Grind ParityMachine ParityCode ParityRectRun PortChart
open PortRecordBank (labels)
open PortRoster (Loaded initial)
open PortLaunch.Records (base)
open PortPivot (phase2)
open TensorBlocks (Table)
variable {F P : Type} {x y z w : Ctrl F P} {t : Table}

def sortInput (t : Table) := gather t ;;ₚ decode ;;ₚ PortClass.cmd

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {D : Job F P} {L : Labels}

def original (D : Job F P) := initial (phase2 D.u D.d).B (phase2 D.u D.d).N

theorem Reload.scope (b : Reload t D x y) :
    output t D.u+4*(4*D.u.n)≤y.index 97 ∧
    roles t D.u+4*D.u.n≤y.index 23 ∧
    103≤output t D.u := by
  have m := b.basePtr
  have n := b.arena
  have l := b.apart.1
  unfold roles output
  unfold base Job.N at m
  omega

theorem Reload.codes (b : Reload t D x y)
    (e : PortRoster.Encoded t D.u (original D) x) :
    ∀ i,i<4*D.u.n → y.index (extent t D.u+i)=(original D i).code := by
  intro i h
  exact (b.words _ (by unfold extent positions;omega)
    (by unfold Job.N;omega)).trans (e i (by omega))

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem sourceLabels (h : Loaded t D L x) (r s : Bool) :
    PortClass.group (4*D.u.n) (original D) (classAt (original D)) r s =
      labels h.toSorted.sample.shot.task r s :=
  PortClass.initialLabels h.toSorted
    (fun i m => (PortClass.initialBits h.toSorted i m).symm) r s

theorem inputs (h : Loaded t D L x) (b : Reload t D x y) :
    ∃ w, Runs D.sc D.u (sortInput t) y w (3314*D.u.n+71) ∧
      PreFrame t D.u y w ∧ Sources w D.u.n h.toSorted.sample.shot.task ∧
      w.index 27=output t D.u ∧ w.index 30≤roles t D.u ∧
      PortClass.Image w (4*D.u.n) (roles t D.u) (extent t D.u)
        (original D) (classAt (original D)) := by
  obtain ⟨a,j,p⟩ := gatherRun D.sc b.layout b.dim
  obtain ⟨z,q,e,ready⟩ := paint D.sc p b.apart.1 (b.codes h.encoded)
  obtain ⟨w,k,d⟩ := PortClass.run D.sc D.u ready
  have bound := b.scope
  have low := b.apart.2
  have still (i : Nat) (m : i<10 ∨ (21<i ∧ i<27) ∨ 37<i) (l : i<103) :
      z.index i=y.index i :=
    (e.keep i (by omega) (.inl (Nat.lt_of_lt_of_le l ready.layout.roles))).trans (p.keep i m)
  have eq := still 97 (by decide) (by decide)
  have ptr := still 23 (by decide) (by decide)
  have sr := d.sources D.positive (by omega) ready.layout.lo (by omega)
    ((still 1 (by decide) (by decide)).trans b.dim) (by omega)
    (by have ar := b.arena;unfold Job.N at ar;omega)
  rw [sourceLabels h,sourceLabels h,sourceLabels h,sourceLabels h] at sr
  refine ⟨w,(j.seq (q.seq k)).mono (by omega),prepareFrame p e d,
    ⟨sr.1,sr.2.1,sr.2.2.1,sr.2.2.2,d.order.1,?_⟩,d.start,?_,d.image ready.layout ready.toImage⟩
  · exact sendersEq (R:=PortLaunch.orderedR D) (C:=PortLaunch.orderedC D)
      rfl (fun i => rfl) (PortLaunch.canonicalAxes D).1.1
  have upper := d.bound
  have m := d.order
  have c := d.ir.stop
  have v := d.ic.stop
  unfold output at upper
  unfold roles;omega

#print axioms Reload.scope
#print axioms Reload.codes
#print axioms sourceLabels
#print axioms inputs

end PortRecordStart
