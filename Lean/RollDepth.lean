import RollTally
import RollLayout
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Compute the least h with N ≤ d^h and both stream lengths (d*b)^h.
Only cursor increments, comparisons, fixed literals, moves and back
edges are used. The number of iterations is not supplied as advice.
Input: register 0 = base of the two consecutive streams, register 1 = N.
Output: exactly the headers consumed by RollRoute.Input.
-/
namespace RollDepth
open Lean.Grind ParityMachine RollCode RollBlocks RollTally RollRoute TensorBlocks
  RollTensor FiveBoundTensor
variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F}
  {h : Nat} {t : Table}

def setup := (.atom (.set 3 0) ;;ₛ .atom (.set 6 1)) ;;ₛ .atom (.set 7 1)

def step (t : Table) := (boost 6 t.d ;;ₛ boost 7 (area t)) ;;ₛ .atom (.inc 3)

def powers (t : Table) := setup ;;ₛ .loop 6 1 (step t)

def per (t : Table) (h : Nat) := (area t)^h*(t.d+area t+15)

structure Powers (t : Table) (x : Tape F) (h : Nat) (y : Tape F) : Prop where
  level : y.ix 3 = h
  rows : y.ix 6 = t.d^h
  areaLen : y.ix 7 = (area t)^h
  scale : y.ix 1 = x.ix 1
  start : y.ix 0 = x.ix 0
  high : ∀ j, 8 ≤ j → y.ix j = x.ix j
  memory : y.mem = x.mem

theorem init (t : Table) (x : Tape F) :
    ∃ y, Runs setup x y 3 ∧ Powers t x 0 y := by
  refine ⟨_,((Runs.atom _ _).seq (Runs.atom _ _)).seq (Runs.atom _ _),rfl,rfl,rfl,
    rfl,rfl,?_,rfl⟩
  intro j hj
  simp only [act,setI,put]
  grind

theorem cost (t : Table) {i h : Nat} (hi : i < h) :
    t.d^i*(t.d+3)+4+((area t)^i*(area t+3)+4)+1 ≤ per t h := by
  have large : t.d ≤ area t := Nat.le_mul_of_pos_right _ t.thin
  have pos := areaPos t
  have l := Nat.pow_le_pow_right pos (Nat.le_of_lt hi)
  have a := Nat.mul_le_mul_right (t.d+3) (Nat.le_trans (Nat.pow_le_pow_left large i) l)
  have b := Nat.mul_le_mul_right (area t+3) l
  have c : 0 < (area t)^h := Nat.pow_pos pos
  unfold per
  simp only [Nat.mul_add] at a b ⊢
  omega

theorem next (s : Powers t x h y) {H : Nat} (lt : h<H) :
    ∃ z, Runs (step t) y z (per t H) ∧ Powers t x (h+1) z := by
  obtain ⟨u,p,a⟩ := grow y (by decide : 6≠4) (by decide) t.d
  obtain ⟨w,q,b⟩ := grow u (by decide : 7≠4) (by decide) (area t)
  have keep (j : Nat) (p4 : j≠4) (p5 : j≠5) (p6 : j≠6) (p7 : j≠7) :
      w.ix j = y.ix j := (b.fixed _ p4 p5 p7).trans (a.fixed _ p4 p5 p6)
  have len := (a.fixed 7 (by decide) (by decide) (by decide)).trans s.areaLen
  refine ⟨_,((p.seq q).seq (Runs.atom _ _)).mono (by rw [s.rows,len];exact cost t lt),
    ?_,?_,?_,?_,?_,?_,b.mem.trans (a.mem.trans s.memory)⟩
  · simp [act,setI,put,keep 3 (by decide) (by decide) (by decide) (by decide),s.level]
  · change w.ix 6 = t.d^(h+1)
    rw [b.fixed _ (by decide) (by decide) (by decide),a.acc,s.rows,Nat.pow_succ]
  · change w.ix 7 = area t^(h+1)
    rw [b.acc,len,Nat.pow_succ]
  · exact (keep 1 (by decide) (by decide) (by decide) (by decide)).trans s.scale
  · exact (keep 0 (by decide) (by decide) (by decide) (by decide)).trans s.start
  intro j hj
  simp only [act,setI,put,show j≠3 by omega,if_false]
  exact (keep j (by omega) (by omega) (by omega) (by omega)).trans (s.high j hj)

theorem compute (t : Table) (x : Tape F) :
    let h := depth t.d (x.ix 1)
    ∃ y, Runs (powers t) x y (3+(h*(per t h+2)+1)) ∧ Powers t x h y := by
  intro h
  obtain ⟨s,p,a⟩ := init t x
  have advance (i : Nat) (hi : i < h) (y : Tape F) (u : Powers t x i y) :
      y.ix 6 < y.ix 1 ∧ ∃ z, Runs (step t) y z (per t h) ∧ Powers t x (i+1) z := by
    refine ⟨?_,next u hi⟩
    rw [u.rows,u.scale]
    exact Nat.lt_of_not_ge (fun ge => Nat.not_le.mpr hi ((depth_iff t.wide).mpr ge))
  have stop (y : Tape F) (u : Powers t x h y) : y.ix 1 ≤ y.ix 6 := by
    rw [u.rows,u.scale]
    exact (depth_iff t.wide).mp (Nat.le_refl _)
  obtain ⟨y,q,b⟩ := RollLoops.iterate (Powers t x) a advance stop
  exact ⟨y,p.seq q,b⟩

def appendBand (d s : Nat) := .atom (.mov d s) ;;ₛ tally d 7 1

theorem advance (x : Tape F) {d : Nat} (small : d < 4) (s : Nat) :
    ∃ y, Runs (appendBand d s) x y (x.ix 7*4+3) ∧ y.ix d = x.ix s+x.ix 7 ∧
      y.mem = x.mem ∧ ∀ j, j ≠ 4 → j ≠ d → y.ix j = x.ix j := by
  let w := act x (.mov d s)
  have same (j : Nat) (ne : j ≠ d) : w.ix j = x.ix j := by simp [w,act,setI,put,ne]
  obtain ⟨y,g,r⟩ := run w (by omega : d ≠ 4) (by decide : 7 ≠ 4) (by omega) 1
  refine ⟨y,((Runs.atom _ _).seq g).mono (by rw [same 7 (by omega)];omega),?_,r.mem,
    fun j u v => (r.fixed _ u v).trans (same j v)⟩
  rw [r.acc,same 7 (by omega),Nat.mul_one]
  simp [w,act,setI,put]

def publish (d : Nat) :=
  (appendBand 1 0 ;;ₛ appendBand 2 1) ;;ₛ
    (.atom (.mov d 1) ;;ₛ .atom (.mov (d+1) 2))

structure Placed (d : Nat) (x y : Tape F) : Prop where
  start : y.ix 0 = x.ix 0
  mid : y.ix 1 = x.ix 0+x.ix 7
  last : y.ix 2 = x.ix 0+x.ix 7+x.ix 7
  depth : y.ix 3 = x.ix 3
  mid2 : y.ix d = y.ix 1
  last2 : y.ix (d+1) = y.ix 2
  mem : y.mem = x.mem
  high : ∀ j, d+2 ≤ j → y.ix j = x.ix j

theorem place (x : Tape F) {d : Nat} (lo : 8 ≤ d) :
    ∃ y, Runs (publish d) x y (x.ix 7*8+8) ∧ Placed d x y := by
  obtain ⟨a,p,l,lmem,left⟩ := advance x (by decide : 1<4) 0
  obtain ⟨b,q,r,rmem,right⟩ := advance a (by decide : 2<4) 1
  have saved := left 7 (by decide) (by decide)
  let y := act (act b (.mov d 1)) (.mov (d+1) 2)
  have moves : Runs (.atom (.mov d 1) ;;ₛ .atom (.mov (d+1) 2)) b y 2 :=
    (Runs.atom _ _).seq (Runs.atom _ _)
  have stable (j : Nat) (u : j ≠ d) (v : j ≠ d+1) : y.ix j = b.ix j := by
    simp [y,act,setI,put,u,v]
  have same (j : Nat) (s : j ≠ 1) (t : j ≠ 2) (a4 : j ≠ 4) (u : j ≠ d)
      (v : j ≠ d+1) : y.ix j = x.ix j :=
    (stable j u v).trans ((right j a4 t).trans (left j a4 s))
  refine ⟨y,((p.seq q).seq moves).mono (by rw [saved];omega),
    same _ (by decide) (by decide) (by decide) (by omega) (by omega),
    ?_,?_,same _ (by decide) (by decide) (by decide) (by omega) (by omega),?_,?_,
    rmem.trans lmem,fun _ _ => same _ (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · rw [stable _ (by omega) (by omega),right _ (by decide) (by decide),l]
  · rw [stable _ (by omega) (by omega),r,l,saved]
  · rw [stable 1 (by omega) (by omega)]
    simp [y,act,setI,put]
  · rw [stable 2 (by omega) (by omega)]
    simp [y,act,setI,put,show 2≠d by omega]

def cmd (t : Table) := powers t ;;ₛ publish (base t)

theorem estimate (t : Table) (h : Nat) :
    3+(h*(per t h+2)+1)+((area t)^h*8+8) ≤
      (t.d+area t+20)*(h+1)*(area t)^h := by
  have one : 0 < (area t)^h := Nat.pow_pos (areaPos t)
  let b := (area t)^h*(t.d+area t+20)
  have wide : per t h+2 ≤ b := by unfold per b;rw [Nat.mul_add,Nat.mul_add _ _ 20];omega
  have room : (area t)^h*8+12 ≤ b := by unfold b;rw [Nat.mul_add];omega
  have eq : (t.d+area t+20)*(h+1)*(area t)^h = h*b+b := by
    rw [←Nat.succ_mul]
    unfold b
    ac_rfl
  rw [eq]
  have := Nat.mul_le_mul_left h wide
  omega

theorem prepare {v : Pair F} (hEq : h = depth t.d (x.ix 1)) (lo : reserve t ≤ x.ix 0)
    (left : ∀ i, i<(area t)^h → x.mem (x.ix 0+i) = v false i)
    (right : ∀ i, i<(area t)^h → x.mem (x.ix 0+(area t)^h+i) = v true i) :
    ∃ y, Runs (cmd t) x y ((t.d+area t+20)*(h+1)*(area t)^h) ∧
      Input t h v y ∧ y.mem = x.mem ∧ y.ix 0 = x.ix 0 ∧
      y.ix 2 = x.ix 0+(area t)^h+(area t)^h ∧ ∀ j, base t+2 ≤ j → y.ix j = x.ix j := by
  have bl := (index t).1
  have ap := areaPos t
  subst h
  obtain ⟨z,p,a⟩ := compute t x
  obtain ⟨y,q,b⟩ := place z (by omega : 8 ≤ base t)
  have first := b.start.trans a.start
  have mid := b.mid
  have last := b.last
  rw [a.start,a.areaLen] at mid last
  have mem := b.mem.trans a.memory
  refine ⟨y,(p.seq q).mono (by rw [a.areaLen];exact estimate t _),?_,mem,first,last,
    fun j hi => (b.high _ hi).trans (a.high _ (by omega))⟩
  refine ⟨b.depth.trans a.level,by rw [first];exact lo,by rw [mid,first],
    by rw [mid,last];omega,by rw [b.mid2,mid];omega,by rw [b.last2,last,b.mid2,mid],
    by rw [b.last2];exact Nat.le_refl _,?_,?_⟩
  · rw [mem,first];exact left
  · rw [mem,b.mid2,mid];exact right

#print axioms advance
#print axioms place
#print axioms estimate
#print axioms prepare

#print axioms init
#print axioms cost
#print axioms next
#print axioms compute
end RollDepth
