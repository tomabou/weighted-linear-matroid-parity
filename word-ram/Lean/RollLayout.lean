import RollPad
import RollRoute
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A concrete packed memory image for the two arguments.  Encoding
specifies the format of the input, not an unpriced machine instruction.
The data portions are consecutive and disjoint.  All high index slots
and field registers outside the two argument intervals are unchanged. -/
namespace RollLayout
open TensorBlocks RollBlocks RollTensor RollCode RollRoute

variable {F : Type} (t : Table)

def place (size start : Nat) (v : Pair F) (old : Nat → F) (j : Nat) :=
  if j < start then old j
  else if j < start+size then v false (j-start)
  else if j < start+size+size then v true (j-(start+size))
  else old j

def headers (h start : Nat) (old : Nat → Nat) (j : Nat) :=
  let mid := start+(area t)^h
  let endPtr := mid+(area t)^h
  if j=0 then start
  else if j=1 then mid
  else if j=2 then endPtr
  else if j=3 then h
  else if j=base t then mid
  else if j=base t+1 then endPtr
  else old j

def encode (h : Nat) (v : Pair F) (x : Tape F) (start : Nat) : Tape F :=
  ⟨headers t h start x.ix,place ((area t)^h) start v x.mem⟩

theorem left {size start i : Nat} (v : Pair F) (old : Nat → F) (lt : i<size) :
    place size start v old (start+i) = v false i := by
  simp [place,show ¬start+i<start by omega,show start+i<start+size by omega]

theorem right {size start i : Nat} (v : Pair F) (old : Nat → F) (lt : i<size) :
    place size start v old (start+size+i) = v true i := by
  rw [place,if_neg (by omega),if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]

theorem outside (h : Nat) (v : Pair F) (x : Tape F) (start : Nat) :
    (∀ j, j < start ∨ start+2*(area t)^h ≤ j →
      (encode t h v x start).mem j = x.mem j) ∧
    (∀ j, base t+2 ≤ j → (encode t h v x start).ix j = x.ix j) := by
  constructor
  · intro j hj
    simp only [encode,place]
    grind
  · intro j hj
    have lo := (index t).1
    simp only [encode,headers]
    grind

theorem ready (h : Nat) (v : Pair F) (x : Tape F) {start : Nat} (startOk : reserve t ≤ start) :
    Input t h v (encode t h v x start) := by
  have lo := (index t).1
  have hdr : (encode t h v x start).ix (base t) = start+(area t)^h := by
    simp only [encode,headers]
    grind
  have endPtr : (encode t h v x start).ix (base t+1) = start+(area t)^h+(area t)^h := by
    simp only [encode,headers]
    grind
  exact ⟨rfl,startOk,rfl,Nat.le_add_right _ _,by rw [hdr]; exact Nat.le_trans startOk (Nat.le_add_right _ _),
    by rw [endPtr,hdr],by rw [endPtr];exact Nat.le_refl _,fun _ hi => left v _ hi,
    fun i hi => by rw [hdr];exact right v _ hi⟩

/-- If the two logical grids are passed in row/column notation,
valid inputs are present at their exact interleaved addresses. -/
theorem input_at (h : Nat) (v : Data F) (x : Tape F) {start : Nat} (startOk : reserve t ≤ start)
    {z : Slot} (hz : z ∈ inputs t h) :
    let y := encode t h (RollPad.pack t h v) x start
    y.mem (y.ix (if z.1 then base t else 0)+atInput t h z) = v z := by
  intro y
  have hread := ready t h (RollPad.pack t h v) x startOk
  have packed := RollPad.packed t h v z hz
  have bound := inputBound t h z
  rcases z with ⟨s,z⟩
  cases s
  · exact (hread.left _ bound).trans packed
  · exact (hread.right _ bound).trans packed

#print axioms left
#print axioms right
#print axioms outside
#print axioms ready
#print axioms input_at
end RollLayout
