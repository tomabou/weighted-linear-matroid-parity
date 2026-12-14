import PortRoleBirth
import PortRoleWrite

/-! Unmarked idle blocks on an arbitrary armed shelf are genuine
two-ended lines. Either roster orientation assigns exactly the
same pair of role words. -/
namespace PortRole
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Replay (Untouched hop jumped hopRun)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortClockShift (code)
open PortScanArena (Arena Protected)
open PortFreshBank (Space)
open StencilPort (header)
open ParityGuard (Role)
open ForestLine.Executable (Book Desk Frontline)
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {N T n R i j k b l p q : Nat} {s : Book P} {a : Desk F P} {f : Frontline F P}
open ForestLine (mate)
open ForestLine.Executable (Shelf)
variable {pool : ForestLine.Executable.Roster}

theorem sameLine (l : a.Lone (a.s.g.block j)) (here : j∈a.shelf.axes)
    {i : Nat} (axis : i∈a.shelf.axes) :
    a.s.g.block i=a.s.g.block j ↔ i=j ∨ i=mate j := by
  obtain ⟨m,_,_,bound⟩ := l
  have atj := (bound j here).mp rfl
  rw [bound i axis]
  unfold mate at *
  omega

variable [Field F] [IntModule P] [LE P] {sc : Scalars P}

theorem sending (rest : a.Resting sc pool (a.s.g.block j)) (l : a.Lone (a.s.g.block j))
    (here : j∈a.shelf.axes) (axis : k∈a.shelf.axes) (eq : a.s.g.block k=a.s.g.block j) :
    pool.send j k ↔ k≠j := by
  have uniq (i) (u : pool.site i) (n : i≠j) : i=mate j :=
    ((sameLine l here (rest.live i u).1).mp (rest.live i u).2).resolve_left n
  have loc := (sameLine l here axis).mp eq
  unfold ForestLine.Executable.Roster.send
  split
  next h =>
    obtain ⟨i,m⟩ := rest.active
    have n : i≠j := fun e=>rest.apart (e.trans h ▸ m)
    have out := uniq i (.inr m) n
    constructor
    · intro yes e
      exact rest.apart (e.trans h ▸ yes)
    · intro e
      rw [loc.resolve_left e,←out]
      exact m
  next h =>
    have eq := uniq pool.stem (.inl rfl) (Ne.symm h)
    exact ⟨fun e k=>h (k.symm.trans e),fun n=>(loc.resolve_left n).trans eq.symm⟩

variable [DecidableEq F] [DecidableLE P] [DecidableEq P] {A : Type} {M : A→Nat→F}
  {rows : List A} {axes : List Nat}

theorem ordinary (ready : f.Ready sc M rows axes)
    (unmarked : f.mark (f.desk.s.g.block j)=none)
    (disc : f.desk.discover=some (i,j)) :
    j∈f.desk.shelf.axes ∧ ∀ k∈f.desk.shelf.axes,
      (f.rising i j).desk.s.g.role k =
        if k=j then .minus else if k=mate j then .plus else f.desk.s.g.role k := by
  obtain ⟨_,_,idle,_,edge⟩ := ready.live.discovered disc
  have here := (Shelf.places ready.live.sparse edge).2
  obtain ⟨rest,_,single⟩ := ready.rest j here idle
  rw [unmarked] at single
  change f.desk.Lone _ at single
  refine ⟨here,fun k m => ?_⟩
  have lines := sameLine single here m
  change (if f.desk.s.g.block k=f.desk.s.g.block j then
    (if (f.pool j).send j k then Role.plus else Role.minus) else _) = _
  by_cases h : f.desk.s.g.block k=f.desk.s.g.block j
  · rw [ite_eq_left h]
    have send := sending rest single here m h
    by_cases e : k=j
    · rw [ite_eq_right (fun s => send.mp s e),ite_eq_left e]
    rw [ite_eq_left (send.mpr e),ite_eq_right e,ite_eq_left ((lines.mp h).resolve_left e)]
  have no : k≠j := fun e=>h (lines.mpr (.inl e))
  have ne : k≠mate j := fun e=>h (lines.mpr (.inr e))
  rw [ite_eq_right h,ite_eq_right no,ite_eq_right ne]

theorem awake (ready : f.Ready sc M rows axes)
    (unmarked : f.mark (f.desk.s.g.block j)=none) (disc : f.desk.discover=some (i,j))
    (wide : 128≤header t) (sp : Space t u x) (arena : Arena t u R x)
    (dim : x.index 1=physical u.n) (gate : x.index 107=j)
    (small : ∀ i∈f.desk.shelf.axes,i<physical u.n) (old : Words u.n R x f.desk) :
    ∃ y, Runs sc u (activate t) x y (452*physical u.n+78) ∧ Safe u.n R x y ∧
      Words u.n R y (f.rising i j).desk := by
  obtain ⟨here,roles⟩ := ordinary ready unmarked disc
  obtain ⟨y,r,g,m,p,same⟩ := activateRun sc wide sp arena dim gate (small _ here)
  refine ⟨y,r,g,fun k mk => ?_⟩
  rw [roles k mk]
  split
  next e => subst k;exact m
  next h =>
    split
    next e => subst k;exact p
    next n => exact (same k h n).trans (old k mk)

#print axioms sameLine
#print axioms sending
#print axioms ordinary
#print axioms awake

end PortRole
