import StencilSeek
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Resolve both source rows at both requested columns with executable
index-register walks. Column descriptors carry the usual quotient and
remainder by w. Address information is independent of the field. -/
namespace StencilResolve
open Lean.Grind StencilCode StencilSeek
open RollCode (Tape)
variable {F : Type} [Field F] [DecidableEq F]
  {x y z : Tape F} {a d p D N w i j : Nat}

def High (x y : Tape F) := ∀ i, 22≤i → y.ix i=x.ix i
def Hops (x : Tape F) (p N w : Nat) :=
  22≤p ∧ ∀ j, j<N → x.ix (p+j)=p+j+w
def Digits (x : Tape F) (D j w : Nat) :=
  22≤D ∧ x.ix D=j/w ∧ x.ix (D+1)=j%w

omit [Field F] [DecidableEq F] in
theorem High.trans (h : High x y) (g : High y z) : High x z :=
  fun _ l => (g _ l).trans (h _ l)

omit [Field F] [DecidableEq F] in
theorem bound (pos : 0<w) (room : N≤64*w*w) (hj : j<N) :
    cost (j/w) (j%w) ≤ 268*w := by
  have q := (Nat.div_lt_iff_lt_mul pos).mpr (Nat.lt_of_lt_of_le hj room)
  have r := Nat.mod_lt j pos
  unfold cost
  omega

theorem one (pos : 0<w) (room : N≤64*w*w) (hj : j<N)
    (safe : Safe a) (free : Free a d)
    (px : Hops x p N w) (dx : Digits x D j w) (h : High x y)
    (start : y.ix a=p) (descr : y.ix d=D) :
    ∃ z, Runs (cmd a d) y z (268*w) ∧ Keep a y z ∧ z.ix a=p+j ∧ High x z := by
  obtain ⟨lo,links⟩ := px
  obtain ⟨low,major,minor⟩ := dx
  have valid : Link y p (j/w) w := by
    intro k lt
    have le := Nat.mul_le_mul_right w (Nat.le_of_lt lt)
    have back := Nat.div_mul_le_self j w
    rw [h _ (by omega),links _ (by omega),Nat.succ_mul,Nat.add_assoc]
  have eq : j=j/w*w+j%w := by rw [Nat.mul_comm];exact (Nat.div_add_mod j w).symm
  obtain ⟨z,e,s,r⟩ := run safe lo free start (by rw [descr];exact low)
    (by rw [descr,h _ low,major]) (by rw [descr,h _ (by omega),minor]) valid eq
  exact ⟨z,e.mono (bound pos room hj),s,r,h.trans (s.high safe)⟩

def both (a b d : Nat) := cmd a d ;;ₜ cmd b d
structure Kept (a b : Nat) (x y : Tape F) : Prop where
  mem : y.mem=x.mem
  fixed : ∀ k, Free a k → Free b k → y.ix k=x.ix k

theorem pair {b p' : Nat} (pos : 0<w) (room : N≤64*w*w) (hj : j<N)
    (sa : Safe a) (sb : Safe b) (ne : a≠b) (fa : Free a d) (fb : Free b d)
    (px : Hops x p N w) (qx : Hops x p' N w) (dx : Digits x D j w) (h : High x y)
    (first : y.ix a=p) (second : y.ix b=p') (descr : y.ix d=D) :
    ∃ z, Runs (both a b d) y z (536*w) ∧ Kept a b y z ∧
      z.ix a=p+j ∧ z.ix b=p'+j ∧ High x z := by
  obtain ⟨u,e,l,r,h1⟩ := one pos room hj sa fa px dx h first descr
  obtain ⟨z,g,k,t,h2⟩ := one pos room hj sb fb qx dx h1
    ((l.fixed b (by unfold Free;unfold Safe at sb;omega)).trans second)
    ((l.fixed d fa).trans descr)
  exact ⟨z,(e.seq g).mono (by omega),⟨k.mem.trans l.mem,
    fun i ai bi => (k.fixed i bi).trans (l.fixed i ai)⟩,
    (k.fixed a (by unfold Free;unfold Safe at sa;omega)).trans r,t,h2⟩

def resolve := both 14 15 21 ;;ₜ both 16 17 12

structure Started (x : Tape F) (p q D E : Nat) : Prop where
  p1 : x.ix 14=p
  q1 : x.ix 15=q
  p2 : x.ix 16=p
  q2 : x.ix 17=q
  d1 : x.ix 21=D
  d2 : x.ix 12=E

structure Result (x y : Tape F) (p q i j : Nat) : Prop where
  mem : y.mem=x.mem
  fixed : ∀ k, k<10 ∨ k=13 ∨ 18≤k → y.ix k=x.ix k
  p1 : y.ix 14=p+i
  q1 : y.ix 15=q+i
  p2 : y.ix 16=p+j
  q2 : y.ix 17=q+j

theorem execute {q E : Nat} (pos : 0<w) (room : N≤64*w*w) (hi : i<N) (hj : j<N)
    (px : Hops x p N w) (qx : Hops x q N w)
    (dx : Digits x D i w) (ex : Digits x E j w) (h : High x y)
    (s : Started y p q D E) :
    ∃ z, Runs resolve y z (1072*w) ∧ Result y z p q i j := by
  obtain ⟨u,e,k,r,t,h1⟩ := pair pos room hi (a:=14) (b:=15) (d:=21)
    (by constructor <;> decide) (by constructor <;> decide) (by decide)
    (by unfold Free;decide) (by unfold Free;decide) px qx dx h s.p1 s.q1 s.d1
  obtain ⟨z,g,l,a,b,_⟩ := pair pos room hj (a:=16) (b:=17) (d:=12)
    (by constructor <;> decide) (by constructor <;> decide) (by decide)
    (by unfold Free;decide) (by unfold Free;decide) px qx ex h1
    ((k.fixed 16 (by unfold Free;decide) (by unfold Free;decide)).trans s.p2)
    ((k.fixed 17 (by unfold Free;decide) (by unfold Free;decide)).trans s.q2)
    ((k.fixed 12 (by unfold Free;decide) (by unfold Free;decide)).trans s.d2)
  refine ⟨z,(e.seq g).mono (by omega),l.mem.trans k.mem,?_,
    (l.fixed 14 (by unfold Free;decide) (by unfold Free;decide)).trans r,
    (l.fixed 15 (by unfold Free;decide) (by unfold Free;decide)).trans t,a,b⟩
  intro i ok
  exact (l.fixed i (by unfold Free;omega) (by unfold Free;omega)).trans
    (k.fixed i (by unfold Free;omega) (by unfold Free;omega))

#print axioms one
#print axioms pair
#print axioms execute
end StencilResolve
