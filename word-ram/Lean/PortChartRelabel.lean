import PortChartHop

/-! A two-word local relabeling primitive. The flag expresses the current side, not an initial basis test. Both comparisons refer to the current physical slot. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open StencilPivotQueue (Pairs words)
variable {t : Table} {d : Bid} {L : Labels} {xs : Pairs}

namespace Replay

structure Untouched (x y : Ctrl F P) (lo hi : Nat) : Prop where
  same : ∀ i, i<lo ∨ hi<i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

structure Changed (t : Table) (u : Input F P) (x y : Ctrl F P) (lo : Nat) : Prop where
  same : ∀ i, (i<lo ∨ 23<i) → (i<flags t u.n ∨ queueBase t u≤i) →
    (i<positions t u ∨ extent t u≤i) → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

section
omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
theorem Untouched.refl (x : Ctrl F P) (lo hi : Nat) : Untouched x x lo hi :=
  ⟨fun _ _=>rfl,rfl,rfl,rfl⟩
theorem Untouched.changed (h : Untouched x y a 23) (t : Table) (u : Input F P) :
    Changed t u x y a := ⟨fun _ hi _ _=>h.same _ hi,h.field,h.val,h.res⟩
theorem Changed.shrink (h : Changed t u x y a) (e : b≤a) : Changed t u x y b :=
  ⟨fun _ hi p q=>h.same _ (by omega) p q,h.field,h.val,h.res⟩
theorem Changed.trans (h : Changed t u x y a) (g : Changed t u y z a) : Changed t u x z a :=
  ⟨fun _ hi p q=>(g.same _ hi p q).trans (h.same _ hi p q),g.field.trans h.field,
    g.val.trans h.val,g.res.trans h.res⟩
theorem flagHigh (t : Table) (n : Nat) : 49<flags t n := by
  have := StencilPivotWindow.ceiling t
  unfold flags archive;omega
theorem margin (t : Table) (u : Input F P) : 49<queueBase t u ∧ queueBase t u≤positions t u := by
  have := flagHigh t u.n
  unfold positions queueBase;omega
theorem Changed.low (h : Changed t u x y a) (li : i<a) (hi : a≤24) : y.index i=x.index i := by
  have := flagHigh t u.n
  have := margin t u
  exact h.same _ (by omega) (by omega) (by omega)
theorem Changed.queue (h : Changed t u x y a) (lo : queueBase t u≤i) (hi : i<positions t u) :
    y.index i=x.index i := by
  have := margin t u
  exact h.same _ (by omega) (by omega) (by omega)
theorem Changed.manifest (h : Changed t u x y a) (s : Manifest t u d x) : Manifest t u d y := by
  apply s.move
  intro i lo hi
  have := StencilPivotWindow.ceiling t
  exact h.same _ (by unfold archive at lo;omega) (.inl hi)
    (.inl (by unfold positions queueBase;omega))
end

def active (x : Ctrl F P) (p : Position) :=
  (x.index 22≠0 ↔ p.row=true) ∧ x.index 23=p.slot

def enter := block [.mov 22 21,.mov 23 16]
def leave := block [.mov 22 11,.mov 23 17]
def switch := fork (.le 22 11) (equal 23 17 enter skip) (equal 23 16 leave skip)

theorem switchRun (sc : Scalars P) (u : Input F P) {p : Position} (h : active x p)
    (zero : x.index 11=0) (one : x.index 21=1) (row : x.index 16=a) (col : x.index 17=b) :
    ∃ y, Runs sc u switch x y 6 ∧ Untouched x y 22 23 ∧ active y (p.switch a b) := by
  obtain ⟨r,l⟩ := p
  have num : x.index 23=l := h.2
  cases r
  · have off : x.index 22=0 := by
      exact Classical.byContradiction (fun nz=>Bool.false_ne_true (h.1.mp nz))
    have cond : test x (.le 22 11) := by rw [test,off,zero];omega
    by_cases e : l=b
    · have eq : x.index 23=x.index 17 := by rw [num,e,col]
      have g := Runs.yes cond (Runs.eq eq (straight sc u x [.mov 22 21,.mov 23 16]) skip)
        (equal 23 16 leave skip)
      refine ⟨_,g.mono (by decide),⟨?_,rfl,rfl,rfl⟩,?_⟩
      · intro i hi
        simp only [after,act,key,ite_eq_right (show i≠22 by omega),ite_eq_right (show i≠23 by omega)]
      · simp [active,Position.switch,e,after,act,setI,put,one,row]
    · have ne : x.index 23≠x.index 17 := by rw [num,col];exact e
      have g := Runs.yes cond (Runs.ne ne (Runs.skip sc u x) enter) (equal 23 16 leave skip)
      refine ⟨_,g.mono (by decide),Untouched.refl _ _ _,?_⟩
      simpa [Position.switch,e] using h
  · have pos : x.index 22≠0 := h.1.mpr rfl
    have cond : ¬test x (.le 22 11) := by rw [test,zero];omega
    by_cases e : l=a
    · have eq : x.index 23=x.index 16 := by rw [num,e,row]
      have g := Runs.no cond (Runs.eq eq (straight sc u x [.mov 22 11,.mov 23 17]) skip)
        (equal 23 17 enter skip)
      refine ⟨_,g.mono (by decide),⟨?_,rfl,rfl,rfl⟩,?_⟩
      · intro i hi
        simp only [after,act,key,ite_eq_right (show i≠22 by omega),ite_eq_right (show i≠23 by omega)]
      · simp [active,Position.switch,e,after,act,setI,put,zero,col]
    · have ne : x.index 23≠x.index 16 := by rw [num,row];exact e
      have g := Runs.no cond (Runs.ne ne (Runs.skip sc u x) leave) (equal 23 17 enter skip)
      refine ⟨_,g.mono (by decide),Untouched.refl _ _ _,?_⟩
      simpa [Position.switch,e] using h

end Replay
end PortChart
