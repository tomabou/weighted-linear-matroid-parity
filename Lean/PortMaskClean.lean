import PortMaskExecute
import PortArmPress
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The high-pair condition is an invariant of the actual store, not
    an input witness giving fresh dummy rows for a contact.  A rank edit
    densifies only its two supplied endpoints; shears preserve every
    completely absent coordinate, including outside the physical rank. -/
namespace PortTwin
open Lean.Grind ParityCode ParityPrice ParityMachine
open StencilClipSpec (fresh preserve preserveCol update)
open FiveStore (Store Mat eval dense Op)
open FiveStoreBudget (tick)
open ForestLine.Executable (Desk Shelf Clip Frontline)
open PortChart.Exit (Harvest Books)
open PortChart.Exit.Sweeper (Cue Plays)
open PortChart.Exit.Sweeper.Evict (Trace)
open PortClipVacant (Pair Zero)
open BoardCalendar (Log)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {F P : Type} {s z mid : Store F} {M : Mat F}
  {D D' I : List Nat} {i j k r b d a n N h w : Nat}
  {g : Shelf F} {f : Frontline F P} {q : Log F P} {c : Clip}
  {e : Cue} {es : List Cue} {S : Nat→Bool} {rev : Bool} [Field F]


def Hollow (D : List Nat) (M : Mat F) : Prop := ∀i,i∉D→fresh M i i

theorem Hollow.start (a : g.Sparse) : Hollow g.axes g.M := by
  intro i h
  constructor
  · intro j
    exact Classical.byContradiction (fun e=>h (List.mem_append_left _ (a.2 i j e).1))
  intro j
  exact Classical.byContradiction (fun e=>h (List.mem_append_right _ (a.2 j i e).2))

theorem Hollow.initial (a : g.Sparse) : Hollow g.axes (eval (FiveStore.initial g.M)) := by
  rw [FiveStore.initial_exact]
  exact .start a

theorem Hollow.grow (a : Hollow D M) (b : D⊆D') : Hollow D' M :=
  fun _ m=>a _ (fun hi=>m (b hi))

theorem Hollow.graft (a : Hollow D M) (e : Cue) : Hollow D (dense M (e.code F)) := by
  intro i l
  obtain ⟨p,q⟩ := a _ l
  unfold PortChart.Exit.Sweeper.Cue.code StencilGraft.op
  split
  · constructor
    · intro j;simp only [dense,p];grind
    intro j;simp only [dense,FiveStore.colCoeff,q,Field.div_eq_mul_inv];grind
  constructor
  · intro j;simp only [dense,FiveStore.rowCoeff,p,Field.div_eq_mul_inv];grind
  intro j;simp only [dense,q];grind

theorem Hollow.rank (a : Hollow D M) (live : D⊆D') (lt₀ : i∈D') (rt₀ : j∈D') :
    Hollow D' (dense M (update M S rev d r i j)) := by
  intro k m
  have zero:=a.grow live k m
  exact ⟨preserve zero.1 (by rintro rfl;contradiction),
    preserveCol zero.2 (by rintro rfl;contradiction)⟩

variable [DecidableEq F]

theorem Hollow.play (a : Hollow D (eval s)) (v : Plays N s es z) :
    Hollow D (eval z) := by
  induction v with
  | stop => exact a
  | @fire st mi po edge _ _ fire _ ih =>
    apply ih
    rw [FiveStore.step_exact fire]
    exact a.graft edge

theorem Hollow.retire (a : Hollow D (eval s)) (v : Trace w s I z j) :
    Hollow D (eval z) := by
  induction v with
  | stop => exact a
  | next row col _ ih =>
    apply ih
    rw [(FiveStoreBudget.tick_spec col).1]
    simp only [dense]
    rw [(FiveStoreBudget.tick_spec row).1]
    exact a

theorem Hollow.clip (a : Hollow g.axes (eval s)) (p : Nat)
    (act : tick w s (PortClip.edit (eval s) c (PortClip.key g c p))=some (z,n))
    (stem : c.stem=some p) : Hollow (g.applyClip c).axes (eval z) := by
  rw [(FiveStoreBudget.tick_spec act).1]
  apply a.rank
  · exact fun _ l=>Shelf.axisRead.mpr (.inl l)
  · apply Shelf.axisRead.mpr
    right;constructor
    · simp [stem]
    unfold PortClip.key;split <;> simp
  apply Shelf.axisRead.mpr
  right;constructor
  · simp [stem]
  unfold PortClip.key;split <;> simp

theorem Hollow.higher (a : Hollow D M) (hi : Desk.spare D≤i) : fresh M i i :=
  a i (fun m=>by have := Desk.spareGt m;omega)

variable [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P} {u : Input F P}
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {h₀ : Harvest F P}

theorem Hollow.free (a : Hollow h₀.front.desk.shelf.axes M) (ok : h₀.Contact sc u) :
    Vacant M h₀.board.newGates := by
  intro p b
  obtain ⟨k,m,rfl⟩:=List.mem_map.mp b
  obtain ⟨_,_,_,_,r,c⟩:=Masks.fresh ok m
  unfold Pair at r c
  unfold Desk.vacant at r c
  exact ⟨(a.higher (i:=(h₀.board.active k).col) (by omega)).1,
    (a.higher (i:=(h₀.board.active k).row) (by omega)).2⟩

#print axioms Hollow.free
#print axioms Hollow.initial
#print axioms Hollow.play
#print axioms Hollow.clip
#print axioms Hollow.retire
end PortTwin
