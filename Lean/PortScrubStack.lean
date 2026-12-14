import PortScrubIssue

/-! Walk parent pointers; each descent and its eventual pop are
accounted together, although the two loops are disjoint in the program. -/
namespace PortScrub
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Exit.Sweeper (Cue Plays stage deck card order lane Within)
open PortChart.Exit.Sweeper.Driver (words tag program price)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {a b e : Cue} {cs ds es ls rs ps qs : List Cue} {D : Nat→Nat}
  {N T M B A n R i j k l p q : Nat} {f : Frontline F P}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

def store : List Atom := [.save 13 14,.inc 13,.mov 14 15,.get 15 14]
def down := loop (.le 15 11) (block store)
def unwind := loop (.le 13 12) render

structure Reading (M i : Nat) (x : Ctrl F P) : Prop where
  pos : x.index 14=cell M i
  next : x.index 15=x.index (cell M i)

theorem push (sc : Scalars P) (u : Input F P)
    (g : DAG N D es) (agenda : Agenda es cs ps)
    (h : Cursor N M k x cs ps) (r : Reading M e.target x) (mem : e∈ps) (fit : k<N) :
    ¬test x (.le 15 11) ∧ ∃ y,Runs sc u (block store) x y 4 ∧ Stable N M k x y ∧
      Cursor N M (k+1) y cs ps ∧ Reading M e.stem y ∧
      y.index (pad M N+k)=cell M e.target := by
  have high := h.origin
  have s := h.top
  have a := h.sheet.live e mem
  have bound := g.legal e (agenda.pending mem)
  have hi : 128≤x.index 13 := by unfold pad at s;omega
  have p : x.index 15=cell M e.stem := r.next.trans a.parent
  let y := after sc x store
  have same (j : Nat) (off : j≠13) (away : j≠14) (e : j≠15) (other : j≠x.index 13) :
      y.index j=x.index j := by
    simp only [y,store,after,act]
    rw [set_ne _ _ e,set_ne _ _ away,set_ne _ _ off,set_ne _ _ other]
  have quiet (j : Nat) (l : j<13 ∨ j=26) : y.index j=x.index j :=
    same _ (by omega) (by omega) (by omega) (by omega)
  have postptr : y.index 14=cell M e.stem := by
    simp only [y,store,after,act]
    rw [set_ne _ _ (by decide),set_eq,set_ne _ _ (by decide),set_ne _ _ (by omega),p]
  refine ⟨by rw [test,h.zero,p];unfold cell;omega,y,straight sc u x store,
    ⟨?_,rfl,rfl,rfl⟩,⟨h.sheet.copy (agenda.stored g) ?_,high,
      (quiet _ (by decide)).trans h.zero,(quiet _ (by decide)).trans h.floor,?_,
      (quiet _ (by decide)).trans h.last,recordKeep h.text ?_⟩,⟨postptr,?_⟩,?_⟩
  · intro j out room
    unfold Outside at out
    unfold stop pad at room
    unfold pad at s
    exact same _ (by omega) (by omega) (by omega) (by omega)
  · intro j l up
    exact same _ (by omega) (by omega) (by omega) (by omega)
  · simp only [y,store,after,act]
    rw [set_ne _ _ (by decide),set_ne _ _ (by decide),set_eq,set_ne _ _ (by omega),s]
    omega
  · intro j l _
    unfold post at l
    unfold pad at s
    exact same _ (by omega) (by omega) (by omega) (by omega)
  ·
    have turn : ∃ w,y=setI w 15 (w.index (w.index 14)) := ⟨_,rfl⟩
    obtain ⟨w,eq⟩ := turn
    rw [eq,set_ne _ _ (by decide)] at postptr
    rw [eq,set_eq,postptr,set_ne _ _ (by unfold cell;omega)]
  · rw [←s]
    simp only [y,store,after,act]
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq,r.pos]

inductive Pops (sc : Scalars P) (u : Input F P) : Ctrl F P → Ctrl F P → Nat → Prop
  | nil (x : Ctrl F P) : Pops sc u x x 0
  | cons {x y z : Ctrl F P} {n : Nat} (guard : ¬test x (.le 13 12)) (run : Runs sc u render x y 21)
      (rest : Pops sc u y z n) : Pops sc u x z (n+1)

theorem Pops.snoc (h : Pops sc u x y n) (q : ¬test y (.le 13 12))
    (r : Runs sc u render y z 21) : Pops sc u x z (n+1) := by
  induction h with
  | nil => exact .cons q r (.nil _)
  | cons m f _ ih => exact .cons m f (ih q r)

theorem Pops.run (h : Pops sc u x y n) (q : test y (.le 13 12)) :
    Runs sc u unwind x y (23*n+1) := by
  induction h with
  | nil => exact Runs.stop sc u q _
  | cons m f _ ih => exact (Runs.again m f (ih q)).mono (by omega)

#print axioms push
#print axioms Pops.snoc
#print axioms Pops.run

end PortScrub
