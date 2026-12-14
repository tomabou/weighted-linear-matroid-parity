import RollTensor
import RollProduct
import TensorCertificate
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Fixed register assignment across the two input transforms.
Index registers 0..6 and the cursor bank are scratch. The four words
above it hold the second input interval, depth, and first transformed
vector. Data vectors and workspace start above a fixed scalar bank. -/
namespace RollRoute
open Lean.Grind RollCode RollScalar RollPower RollBlocks RollTensor TensorBlocks
  ParityMachine ParityBridge
attribute [local instance] Semiring.natCast Ring.intCast

variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F} {t : Table}
  {h : Nat} {v : Pair F}

def base (t : Table) := 7+area t+t.r
def reserve (t : Table) := max
  (max (limit (area t) (beforeCode t false)) (limit (area t) (beforeCode t true)))
  (limit t.r (afterCode t))

theorem scratch (t : Table) (s : Bool) :
    limit (area t) (beforeCode t s) ≤ reserve t := by
  cases s <;> unfold reserve <;> omega

theorem last (t : Table) : limit t.r (afterCode t) ≤ reserve t := Nat.le_max_right _ _

theorem index (t : Table) : 7+area t ≤ base t ∧ 7+t.r ≤ base t := by unfold base;omega

omit [DecidableEq F] in
theorem rank_pos (ok : Valid t F) : 0 < t.r := by
  let a : Data F := fun i => if i.2 = (0,0) then 1 else 0
  have hd : 0 < t.d := by have := t.wide;omega
  have p : product t.b a (0,0) = 1 := by
    have one := TensorCertificate.pick List.nodup_range (List.mem_range.mpr t.thin)
      (fun _ => (1:F))
    apply Eq.trans _ one
    apply congr_lin
    intro i _
    by_cases e : i=0
    · simp [a,e,Semiring.one_mul]
    · simp [a,e,Semiring.zero_mul]
  have eq := ok.eqn (0,0) (grid_mem.mpr ⟨hd,hd⟩) a
  rw [p] at eq
  by_cases r : t.r=0
  · rw [r] at eq
    have bad : (0:F) = 1 := eq
    exact False.elim (Field.zero_ne_one bad)
  omega

structure Input (t : Table) (h : Nat) (v : Pair F) (x : Tape F) : Prop where
  depth : x.ix 3 = h
  leftLo : reserve t ≤ x.ix 0
  leftEnd : x.ix 1 = x.ix 0 + (area t)^h
  leftSpace : x.ix 1 ≤ x.ix 2
  rightLo : reserve t ≤ x.ix (base t)
  rightEnd : x.ix (base t+1) = x.ix (base t) + (area t)^h
  rightSpace : x.ix (base t+1) ≤ x.ix 2
  left : ∀ i, i<(area t)^h → x.mem (x.ix 0+i) = v false i
  right : ∀ i, i<(area t)^h → x.mem (x.ix (base t)+i) = v true i

def move (d : Nat) :=
  .atom (.mov (d+3) 0) ;;ₛ .atom (.mov 0 d) ;;ₛ .atom (.mov 1 (d+1)) ;;ₛ .atom (.mov 3 (d+2))

structure Moved (x : Tape F) (d : Nat) (y : Tape F) : Prop where
  mem : y.mem = x.mem
  start : y.ix 0 = x.ix d
  finish : y.ix 1 = x.ix (d+1)
  fresh : y.ix 2 = x.ix 2
  depth : y.ix 3 = x.ix (d+2)
  saved : y.ix (d+2) = x.ix (d+2)
  left : y.ix (d+3) = x.ix 0
  high : ∀ i, d+4 ≤ i → y.ix i = x.ix i

theorem relocate (x : Tape F) {d : Nat} (lo : 7≤d) :
    ∃ y, Runs (move d) x y 4 ∧ Moved x d y := by
  refine ⟨_,(Runs.atom _ (.mov (d+3) 0)).seq ((Runs.atom _ (.mov 0 d)).seq
    ((Runs.atom _ (.mov 1 (d+1))).seq (Runs.atom _ (.mov 3 (d+2))))),
    rfl,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [act,setI,put,if_true]
    intros
    grind

def part (t : Table) (s : Bool) := power (area t) t.r (beforeCode t s)
def amount (t : Table) (s : Bool) (h : Nat) := 2 + pay (area t) t.r (beforeCode t s) h 1

def first (t : Table) :=
  (.atom (.mov (base t+2) 3) ;;ₛ part t false) ;;ₛ move (base t)

structure Preserve (t : Table) (x y : Tape F) : Prop where
  alloc : x.ix 2 ≤ y.ix 2
  high : ∀ i, base t+4 ≤ i → y.ix i = x.ix i
  stable : ∀ i, reserve t ≤ i → i < x.ix 2 → y.mem i = x.mem i

omit [Field F] [DecidableEq F] in
theorem Preserve.trans {z : Tape F} (h : Preserve t x y) (l : Preserve t y z) : Preserve t x z :=
  ⟨Nat.le_trans h.alloc l.alloc,fun _ hi => (l.high _ hi).trans (h.high _ hi),
    fun i lo hi => (l.stable i lo (Nat.lt_of_lt_of_le hi h.alloc)).trans (h.stable i lo hi)⟩

structure Left (t : Table) (h : Nat) (v : Pair F) (y : Tape F) : Prop where
  ready : Start y (area t) (beforeCode t true) h 1 (v true)
  saved : y.ix (base t+2) = h
  leftLo : reserve t ≤ y.ix (base t+3)
  leftSpace : y.ix (base t+3)+t.r^h ≤ y.ix 2
  left : ∀ i, i<t.r^h → y.mem (y.ix (base t+3)+i) = lift t h v false i

theorem run_left (ok : Valid t F) (s : Input t h v x) :
    ∃ y, Runs (first t) x y ((1+amount t false h)+4) ∧ Preserve t x y ∧ Left t h v y := by
  let d := base t
  have lo : 7+area t ≤ d := (index t).1
  let w := act x (.mov (d+2) 3)
  have away (j : Nat) (hj : j ≠ d+2) : w.ix j = x.ix j := by
    simp only [w,act,setI,put,hj,if_false]
  have w0 := away 0 (by omega)
  have w1 := away 1 (by omega)
  have w2 := away 2 (by omega)
  have ready : Start w (area t) (beforeCode t false) h 1 (v false) := by
    refine ⟨by rw [w0]; exact Nat.le_trans (scratch _ _) s.leftLo,
      by rw [w0,w1,Nat.mul_one,s.leftEnd],by rw [w1,w2];exact s.leftSpace,
      by rw [away 3 (by omega),s.depth],?_⟩
    rw [Nat.mul_one]
    intro i hi
    rw [w0]
    exact s.left i hi
  obtain ⟨z,run,r⟩ := RollPower.execute (areaPos t) (rank_pos ok)
    (RollBlocks.before_ok t ok false) ready
  obtain ⟨y,mv,a⟩ := relocate z (by omega : 7≤d)
  have high (i : Nat) (hi : d≤i) (ne : i ≠ d+2) : z.ix i = x.ix i :=
    (r.fixed i (by omega)).trans (away i ne)
  have old : z.ix (d+2) = h := by rw [r.fixed _ (by omega)];simpa [w,act,setI,put] using s.depth
  have addr0 : y.ix 0 = x.ix d := a.start.trans (high d (Nat.le_refl _) (by omega))
  have addr1 : y.ix 1 = x.ix (d+1) := a.finish.trans (high _ (by omega) (by omega))
  have preserves : Preserve t x y := by
    refine ⟨?_,?_,?_⟩
    · rw [a.fresh,←w2];exact r.bump
    · intro i hi
      change d+4 ≤ i at hi
      rw [a.high i hi,high i (by omega) (by omega)]
    · intro i l u
      rw [a.mem,r.stable i (Nat.le_trans (scratch _ _) l) (by rw [w2];exact u)]
      rfl
  refine ⟨y,((Runs.atom _ _).seq run).seq mv,preserves,⟨?_,?_,?_,?_,?_⟩,a.saved.trans old,?_,?_,?_⟩
  · rw [addr0];exact Nat.le_trans (scratch _ _) s.rightLo
  · rw [addr1,addr0,Nat.mul_one];exact s.rightEnd
  · rw [addr1];exact Nat.le_trans s.rightSpace preserves.alloc
  · exact a.depth.trans old
  · rw [Nat.mul_one]
    intro i hi
    have l : reserve t ≤ x.ix d := s.rightLo
    have bound : x.ix (d+1) = x.ix d + area t^h := s.rightEnd
    have endPtr : x.ix (d+1) ≤ x.ix 2 := s.rightSpace
    rw [addr0,preserves.stable _ (by omega) (by omega)]
    exact s.right _ hi
  · rw [a.left]; exact Nat.le_trans s.leftLo (w0 ▸ r.monotone)
  · rw [a.left,a.fresh]
    have dim := r.dim
    rw [Nat.mul_one] at dim
    rw [←dim];exact r.space
  · intro i hi
    rw [a.left,a.mem]
    exact r.output i (by simpa using hi)

def both (t : Table) := first t ;;ₛ part t true
def bothCost (t : Table) (h : Nat) := ((1+amount t false h)+4)+amount t true h

structure Both (t : Table) (h : Nat) (v : Pair F) (y : Tape F) : Prop where
  saved : y.ix (base t+2) = h
  vectors : RollProduct.Source y (base t+2) (t.r^h) (lift t h v false) (lift t h v true)

theorem run_both (ok : Valid t F) (s : Input t h v x) :
    ∃ z, Runs (both t) x z (bothCost t h) ∧ Preserve t x z ∧ Both t h v z := by
  obtain ⟨y,e,p,r⟩ := run_left ok s
  obtain ⟨z,g,q⟩ := RollPower.execute (areaPos t) (rank_pos ok)
    (RollBlocks.before_ok t ok true) r.ready
  have hi := (index t).1
  have stay : Preserve t y z := ⟨q.bump,fun i l => q.fixed i (by omega),
    fun i lo lt => q.stable i (Nat.le_trans (scratch _ _) lo) lt⟩
  have left := q.fixed (base t+3) (by omega)
  refine ⟨z,e.seq g,p.trans stay,(q.fixed _ (by omega)).trans r.saved,by omega,?_,?_,
    q.space,?_,?_⟩
  · simpa using q.dim
  · rw [left]
    exact Nat.le_trans r.leftSpace q.bump
  · intro i lt
    have l := r.leftLo
    have u := r.leftSpace
    rw [left,stay.stable _ (by omega) (by omega)]
    exact r.left i lt
  · intro i lt
    exact q.output _ (by simpa using lt)

#print axioms rank_pos
#print axioms run_left
#print axioms run_both
end RollRoute
