import PortChartReserve
import PortChartReplay
import PortBitmapLead
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Persistent *physical-slot* classes, not a second copy of the queue.
The temporary pair of N-word bitmaps can be destroyed by compaction and
peeling. The third N-word bank tracks the chart and the selected subminor
simultaneously. It is beyond the permanent endpoint position map. -/
namespace PortRoster
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud PortPivot
open PortEvent hiding flags
open ParityPriceDigits (count)
open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open StencilRelink (Buffer)
open PortChart.Replay (Untouched jumped hop hopRun)
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {x y z : Ctrl F P} {t : Table}
variable {R C : List Nat} {N i j : Nat}

inductive Slot where
  | off | row | col | chosenRow | chosenCol
  deriving DecidableEq

namespace Slot
def code : Slot → Nat
  | .off => 0
  | .row => 1
  | .col => 2
  | .chosenRow => 3
  | .chosenCol => 4

def ofCode : Nat → Slot
  | 0 => .off
  | 1 => .row
  | 2 => .col
  | 3 => .chosenRow
  | _ => .chosenCol

@[simp] theorem decode (s : Slot) : ofCode s.code = s := by cases s <;> rfl

def pick : Slot → Slot
  | .row => .chosenRow
  | .col => .chosenCol
  | s => s

def clear : Slot → Slot
  | .chosenRow => .row
  | .chosenCol => .col
  | s => s

def rows (only : Bool) : Slot → Bool
  | .row => !only
  | .chosenRow => true
  | _ => false
def cols (only : Bool) : Slot → Bool
  | .col => !only
  | .chosenCol => true
  | _ => false
end Slot

abbrev Roster := Nat → Slot

def initial (R C : List Nat) : Roster :=
  fun i => if i∈R then .row else if i∈C then .col else .off

def edit (r : Roster) (j : Nat) (f : Slot → Slot) : Roster :=
  fun i => if i=j then f (r i) else r i

structure Shows (N : Nat) (r : Roster) (only : Bool) (R C : List Nat) : Prop where
  rows : ∀ i, i<N → (Slot.rows only (r i)=true ↔ i∈R)
  cols : ∀ i, i<N → (Slot.cols only (r i)=true ↔ i∈C)

theorem full (N : Nat) (h : ∀ i, i∈R → i∈C → False) : Shows N (initial R C) false R C := by
  constructor <;> intro i _
  · by_cases a : i∈R <;> by_cases b : i∈C <;> simp [Slot.rows,initial,a,b]
  by_cases a : i∈R
  · simp [Slot.cols,initial,a];exact h i a
  by_cases b : i∈C <;> simp [Slot.cols,initial,a,b]

theorem empty (N : Nat) (R C : List Nat) : Shows N (initial R C) true [] [] := by
  constructor <;> intro i _ <;> by_cases a : i∈R <;> by_cases b : i∈C <;>
    simp [Slot.rows,Slot.cols,initial,a,b]

theorem Shows.reorder {r : Roster} {only : Bool} {S T : List Nat}
    (h : Shows N r only R C) (a : R.Perm S) (b : C.Perm T) :
    Shows N r only S T :=
  ⟨fun i l => (h.rows i l).trans a.mem_iff,fun i l => (h.cols i l).trans b.mem_iff⟩

def Encoded (t : Table) (u : Input F P) (r : Roster) (x : Ctrl F P) :=
  ∀ i, i<64*u.n → x.index (extent t u+i)=(r i).code

structure Layout (t : Table) (u : Input F P) (x : Ctrl F P) : Prop where
  dim : x.index (header t)=64*u.n
  pairs : x.index (archive t u.n+1)=count u
  small : count u≤64*u.n
  room : extent t u+64*u.n≤x.index (header t+1)

structure Split (t : Table) (u : Input F P) : Prop where
  reserved : header t+8≤StencilPivotCursor.key (directory t u.n) (64*u.n)
  terminal : StencilPivotCursor.key (directory t u.n) (64*u.n)+2=archive t u.n
  manifest : archive t u.n+6=flags t u.n
  flags : PortChart.flags t u.n+count u=queueBase t u
  bitmap : queueBase t u+2*(64*u.n)=positions t u
  labels : positions t u+count u=extent t u

theorem regions (t : Table) (u : Input F P) : Split t u :=
  ⟨by unfold StencilPivotCursor.key directory;omega,(archiveDir t u.n).symm,rfl,rfl,rfl,rfl⟩

theorem bounds (t : Table) (u : Input F P) :
    49≤header t ∧ header t+1<queueBase t u ∧
    49<queueBase t u ∧ queueBase t u+2*(64*u.n)≤extent t u := by
  have := StencilPivotWindow.ceiling t
  unfold extent positions queueBase flags archive;omega

structure Frame (t : Table) (u : Input F P) (x y : Ctrl F P) : Prop where
  same : ∀ i, (i<10 ∨ 21<i) → (i<queueBase t u ∨ positions t u≤i) →
    (i<extent t u ∨ extent t u+64*u.n≤i) → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Frame.refl (t : Table) (u : Input F P) (x : Ctrl F P) : Frame t u x x :=
  ⟨fun _ _ _ _=>rfl,rfl,rfl,rfl⟩
theorem Frame.trans (f : Frame t u x y) (g : Frame t u y z) : Frame t u x z :=
  ⟨fun i a b c=>(g.same i a b c).trans (f.same i a b c),g.field.trans f.field,
    g.val.trans f.val,g.res.trans f.res⟩
theorem Frame.scratch (h : Untouched x y 10 21) (t : Table) (u : Input F P) : Frame t u x y :=
  ⟨fun _ a _ _=>h.same _ a,h.field,h.val,h.res⟩

theorem Frame.layout (f : Frame t u x y) (p : Layout t u x) : Layout t u y := by
  have := bounds t u
  have e : archive t u.n+1<queueBase t u := by unfold queueBase flags;omega
  have a : header t+1<archive t u.n := by unfold archive;omega
  exact ⟨(f.same _ (by omega) (by omega) (by omega)).trans p.dim,
    (f.same _ (by omega) (by omega) (by omega)).trans p.pairs,p.small,
    by rw [f.same _ (by omega) (by omega) (by omega)];exact p.room⟩

theorem Frame.manifest {d : Bid} (f : Frame t u x y) (h : Manifest t u d x) :
    Manifest t u d y := by
  apply h.move
  intro i l h
  have := bounds t u
  have a : header t+1<archive t u.n := by unfold archive;omega
  have b : flags t u.n≤queueBase t u := Nat.le_add_right _ _
  exact f.same _ (by omega) (by omega) (by omega)

theorem Frame.tracks {L : Labels} (f : Frame t u x y) (h : Tracks t u L x) : Tracks t u L y := by
  have := bounds t u
  have a : header t+1<flags t u.n := by unfold flags archive;omega
  have b : flags t u.n+count u=queueBase t u := rfl
  have c : positions t u+count u=extent t u := rfl
  have d : queueBase t u≤positions t u := Nat.le_add_right _ _
  apply h.move <;> intro i l <;> exact f.same _ (by omega) (by omega) (by omega)

theorem Frame.buffer [Field F] {s : FiveStore.Store F} {w : Nat} (f : Frame t u x y)
    (p : Layout t u x) (b : Buffer t s (64*u.n) w (directory t u.n) (tape x)) :
    Buffer t s (64*u.n) w (directory t u.n) (tape y) := by
  apply StencilPivotWindow.keep b
  · intro i h
    have := bounds t u
    have a := (regions t u).terminal
    have c := (regions t u).labels
    have d : archive t u.n≤queueBase t u := by unfold queueBase flags;omega
    have k := p.room
    change i<7 ∨ i=9 ∨ (header t≤i ∧ i<StencilPivotCursor.key (directory t u.n) (64*u.n)) ∨
      x.index (header t+1)≤i at h
    exact f.same _ (by omega) (by omega) (by omega)
  intro i _
  exact congrFun f.field i

#print axioms full
#print axioms regions
#print axioms Frame.buffer
end PortRoster
