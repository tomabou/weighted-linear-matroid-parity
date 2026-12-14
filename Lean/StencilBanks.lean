import StencilClear

/-! Allocate four new matrices: two selector coefficient bands and
two zero-padded chronological factor bands. The old base is never
modified. Physical register 17 keeps the new row-major base address.
The caller-owned descriptor header and selector banks are untouched. -/
namespace StencilBanks
open Lean.Grind ParityMachine StencilCode
open RollCode (Tape setI)
open StencilClear (Placed clear)

def seed : List Atom := [.mov 2 21,.set 12 1,.mov 17 9]

def cmd (d : Nat) :=
  (((block seed ;;ₜ StencilClear.cmd 13 12 d) ;;ₜ StencilClear.cmd 14 12 d) ;;ₜ
    StencilClear.cmd 15 d (d+7)) ;;ₜ StencilClear.cmd 16 (d+7) d

def fee (N w : Nat) :=
  (((3+StencilClear.cost 1 N)+StencilClear.cost 1 N)+StencilClear.cost N w)+StencilClear.cost w N

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {d j k r c u v N w : Nat}

structure Band (x : Tape F) (j r c low : Nat) : Prop where
  start : low≤x.ix j
  finish : x.ix j+r*c≤x.ix 2
  empty : ∀ i, i<r → ∀ k, k<c → x.mem (x.ix j+i*c+k)=0

omit [DecidableEq F] in
theorem band (p : Placed x y j r c) (lo : u≤x.ix 2) : Band y j r c u :=
  ⟨by rw [p.base];exact lo,by rw [p.base,p.endPtr];exact Nat.le_refl _,p.data⟩

omit [DecidableEq F] in
theorem Band.pass {low : Nat} (src : Band x j r c low) (p : Placed x y k u v)
    (safe : 2≤low) (hi : 10≤j) (ne : j≠k) : Band y j r c low := by
  have start := src.start
  have limit := src.finish
  rw [←p.fixed _ hi ne] at start
  refine ⟨start,by rw [p.fixed _ hi ne,p.endPtr];omega,?_⟩
  intro i li a la
  have index := RollLayer.address li la
  rw [p.fixed _ hi ne,p.stable _ (by rw [p.fixed _ hi ne] at start;omega) (by omega)]
  exact src.empty i li a la

structure Space (x y : Tape F) : Prop where
  endPtr : x.ix 21≤y.ix 2
  base : y.ix 17=x.ix 9
  one : y.ix 12=1
  stable : ∀ i, 2≤i → i<x.ix 21 → y.mem i=x.mem i
  high : ∀ i, 18≤i → y.ix i=x.ix i

omit [DecidableEq F] in
theorem Space.pass (s : Space x y) (p : Placed y z j r c)
    (lo : 13≤j) (hi : j≤16) : Space x z :=
  ⟨by rw [p.endPtr];exact Nat.le_trans s.endPtr (Nat.le_add_right _ _),
    (p.fixed _ (by decide) (by omega)).trans s.base,
    (p.fixed _ (by decide) (by omega)).trans s.one,
    fun i l lt => (p.stable i l (Nat.lt_of_lt_of_le lt s.endPtr)).trans (s.stable i l lt),
    fun i high => (p.fixed _ (by omega) (by omega)).trans (s.high _ high)⟩

structure Fresh (x y : Tape F) (N w : Nat) : Prop extends Space x y where
  left : Band y 13 1 N (x.ix 21)
  right : Band y 14 1 N (x.ix 21)
  u : Band y 15 N w (x.ix 21)
  v : Band y 16 w N (x.ix 21)
  lr : y.ix 13+N≤y.ix 14
  ru : y.ix 14+N≤y.ix 15
  uv : y.ix 15+N*w≤y.ix 16

theorem start (x : Tape F) : ∃ y, Runs (block seed) x y 3 ∧ Space x y := by
  refine ⟨_,straight x seed,Nat.le_refl _,rfl,rfl,fun _ _ _ => rfl,?_⟩
  intro i hi
  simp only [seed,after,act,setI,put,show i≠2 by omega,show i≠12 by omega,show i≠17 by omega,
    ite_false]

theorem run (lo : 2≤x.ix 21) (safe : 22≤d) (dim : x.ix d=N) (width : x.ix (d+7)=w)
    (pn : 0<N) (pw : 0<w) : ∃ y, Runs (cmd d) x y (fee N w) ∧ Fresh x y N w := by
  obtain ⟨a,e,a0⟩ := start x
  obtain ⟨b,f,r⟩ := clear (Nat.le_trans lo a0.endPtr) (by decide : 10≤13)
    (by decide) (by omega) (by decide) (by omega) a0.one
    ((a0.high _ (by omega)).trans dim) (by decide) pn
  have b0 := a0.pass r (by decide) (by decide)
  have b1 := band r a0.endPtr
  obtain ⟨c,g,s⟩ := clear (Nat.le_trans lo b0.endPtr) (by decide : 10≤14)
    (by decide) (by omega) (by decide) (by omega) b0.one
    ((b0.high _ (by omega)).trans dim) (by decide) pn
  have c0 := b0.pass s (by decide) (by decide)
  have c1 := b1.pass s lo (by decide) (by decide)
  have c2 := band s b0.endPtr
  obtain ⟨u,h,t⟩ := clear (Nat.le_trans lo c0.endPtr) (by decide : 10≤15)
    (by omega) (by omega) (by omega) (by omega) ((c0.high _ (by omega)).trans dim)
    ((c0.high _ (by omega)).trans width) pn pw
  have u0 := c0.pass t (by decide) (by decide)
  have u1 := c1.pass t lo (by decide) (by decide)
  have u2 := c2.pass t lo (by decide) (by decide)
  have u3 := band t c0.endPtr
  obtain ⟨v,k,q⟩ := clear (Nat.le_trans lo u0.endPtr) (by decide : 10≤16)
    (by omega) (by omega) (by omega) (by omega) ((u0.high _ (by omega)).trans width)
    ((u0.high _ (by omega)).trans dim) pw pn
  refine ⟨v,(((e.seq f).seq g).seq h).seq k,u0.pass q (by decide) (by decide),
    u1.pass q lo (by decide) (by decide),u2.pass q lo (by decide) (by decide),
    u3.pass q lo (by decide) (by decide),band q u0.endPtr,?_,?_,?_⟩
  · rw [q.fixed 13 (by decide) (by decide),q.fixed 14 (by decide) (by decide),
      t.fixed 13 (by decide) (by decide),t.fixed 14 (by decide) (by decide),
      s.fixed 13 (by decide) (by decide),s.base]
    simpa using b1.finish
  · rw [q.fixed 14 (by decide) (by decide),q.fixed 15 (by decide) (by decide),
      t.fixed 14 (by decide) (by decide),t.base]
    simpa using c2.finish
  · rw [q.fixed 15 (by decide) (by decide),q.base];exact u3.finish

#print axioms Band.pass
#print axioms run
end StencilBanks
