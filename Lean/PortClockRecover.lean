import PortClockSweep

/-! Reconstruct the role table from durable roster codes. Pointer 23
and the extent words are recomputed by the program, not assumed to
survive the raw read or the last heap probe. -/
namespace PortClockShift
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open ParityPrice (Lex half)
open ParityGuard (Role move)
open PortIndexPacket (price)
open PortLaunch.Records (ptr)
open TensorBlocks (Table)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x y z w : Ctrl F P} {u : Input F P} {sc : Scalars P} {δ : Lex P}
  {B T M p i j k : Nat}
open PortRoster (Layout Roster)
open PortRecordStart (classAt quota quotaRun paint Quota roles output decode)
variable {t : Table} {r : Roster}

def pbase (t : Table) (u : Input F P) := queueBase t u+64*u.n

def reload (t : Table) :=
  PortRoster.prep t ;;ₚ block [.mov 23 14] ;;ₚ quota

def recover (t : Table) := reload t ;;ₚ decode

theorem resetRun (sc : Scalars P) (h : Layout t u x) (dim : x.index 1=64*u.n) :
    ∃ y, Runs sc u (reload t) x y (2988*u.n+32) ∧
      Quota t u (setI x 23 (pbase t u)) y ∧ y.index 23=pbase t u := by
  obtain ⟨v,l,m,j⟩ := PortRoster.prepRun sc h
  let w := setI v 23 (v.index 14)
  have d : w.index 1=64*u.n := (m.same 1 (by decide)).trans dim
  have e : w.index 23=pbase t u := j.right
  obtain ⟨y,k,b⟩ := quotaRun sc u d
  refine ⟨y,(l.seq ((straight sc u v [.mov 23 14]).seq k)).mono (by change _+(1+_)≤_;omega),
    ⟨⟨?_,b.field.trans m.field,b.val.trans m.val,b.res.trans m.res⟩,?_,b.size,?_,?_⟩,
    (b.keep _ (by decide)).trans e⟩
  · intro i lo
    rw [b.keep _ lo]
    by_cases eq : i=23
    · subst i;exact e
    unfold w
    rw [set_ne _ _ eq,set_ne _ _ eq,m.same i (by omega)]
  · rw [b.out]
    have left : w.index 10=queueBase t u := j.left
    rw [left];unfold output;omega
  · rw [b.dest]
    have left : w.index 10=queueBase t u := j.left
    rw [left];unfold roles;omega
  rw [b.base]
  exact j.memory

structure Reloaded (t : Table) (u : Input F P) (r : Roster) (x y : Ctrl F P) : Prop where
  keep : ∀ i,i<10 ∨ i=22 ∨ 37<i → i<roles t u ∨ roles t u+4*u.n≤i →
    y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result
  ptr : y.index 23=pbase t u
  image : PortClass.Start y (4*u.n) (roles t u) (extent t u) (output t u) r (classAt r)

theorem recoverRun (sc : Scalars P) (h : Layout t u x) (dim : x.index 1=64*u.n)
    (safe : 103≤queueBase t u)
    (sides : ∀ j,j<4*u.n → x.index (extent t u+j)=(r j).code) :
    ∃ y, Runs sc u (recover t) x y (3026*u.n+37) ∧ Reloaded t u r x y := by
  obtain ⟨v,l,a,b⟩ := resetRun sc h dim
  have codes (j) (lo : j<4*u.n) :
      (setI x 23 (pbase t u)).index (extent t u+j)=(r j).code := by
    rw [set_ne _ _ (by unfold extent positions;omega),sides _ lo]
  obtain ⟨y,g,d,m⟩ := paint sc a safe codes
  have low := m.layout.roles
  refine ⟨y,(l.seq g).mono (by omega),?_,d.val.trans a.val,d.field.trans a.field,d.res.trans a.res,
    (d.keep _ (by decide) (by omega)).trans b,m⟩
  intro i hi free
  rw [d.keep _ (by omega) free,a.keep _ (by omega),set_ne _ _ (by omega)]

#print axioms resetRun
#print axioms recoverRun

end PortClockShift
