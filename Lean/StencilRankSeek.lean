import StencilRankLayout

/-! Compute the two append pointers from the actual width counter:
U+k and V+k*N. The width k, N and the array starts are data. No
multiplication or address addition is built into the instruction set. -/
namespace StencilRankSeek
open Lean.Grind RollCode ParityMachine

def init :=
  .atom .zero ;;ₛ .atom (.mov 10 0) ;;ₛ .atom (.mov 11 3) ;;ₛ
    .atom (.mov 12 7) ;;ₛ .atom (.mov 13 8) ;;ₛ .atom (.set 14 0)
def body := RollTally.tally 11 1 1 ;;ₛ .atom (.inc 14)
def cmd := ((init ;;ₛ RollTally.tally 10 9 1) ;;ₛ .loop 14 9 body) ;;ₛ .atom (.set 14 0)
def cost (N k : Nat) := ((6+(k*(1+3)+2))+(k*(N*(1+3)+2+1+2)+1))+1
def Free (i : Nat) := i<4 ∨ (5≤i ∧ i≤9) ∨ 15≤i

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F} {i N k : Nat}

structure Cursors (x y : Tape F) (N k i : Nat) : Prop where
  fixed : ∀ l, Free l → y.ix l=x.ix l
  zero : y.mem 0=0
  mem : ∀ l, 2≤l → y.mem l=x.mem l
  u : y.ix 10=x.ix 0+k
  v : y.ix 11=x.ix 3+i*N
  a : y.ix 12=x.ix 7
  b : y.ix 13=x.ix 8
  count : y.ix 14=i

theorem start (x : Tape F) (N : Nat) (used : x.ix 9=k) :
    ∃ y, Runs (init ;;ₛ RollTally.tally 10 9 1) x y (6+(k*(1+3)+2)) ∧
      Cursors x y N k 0 := by
  obtain ⟨z,run,e⟩ : ∃ z, Runs init x z 6 ∧ Cursors x z N 0 0 := by
    refine ⟨_,(Runs.atom _ .zero).seq ((Runs.atom _ (.mov 10 0)).seq
      ((Runs.atom _ (.mov 11 3)).seq ((Runs.atom _ (.mov 12 7)).seq
      ((Runs.atom _ (.mov 13 8)).seq (Runs.atom _ (.set 14 0)))))),?_,?_,?_,rfl,?_,rfl,rfl,rfl⟩
    · intro l safe
      unfold Free at safe
      simp only [act,setI,setF,put]
      grind
    · simp [act,setI,setF,put];grind
    · intro l hi
      simp only [act,setI,setF,put,show l≠0 by omega,ite_false]
    · simp [act,setI,setF,put]
  obtain ⟨y,g,m⟩ := RollTally.run z (by decide : 10≠4) (by decide : 9≠4) (by decide) 1
  rw [e.fixed 9 (by unfold Free;omega),used] at g m
  refine ⟨y,run.seq g,?_,by rw [m.mem];exact e.zero,by rw [m.mem];exact e.mem,
    by rw [m.acc,e.u,Nat.add_zero,Nat.mul_one],(m.fixed _ (by decide) (by decide)).trans e.v,
    (m.fixed _ (by decide) (by decide)).trans e.a,(m.fixed _ (by decide) (by decide)).trans e.b,
    (m.fixed _ (by decide) (by decide)).trans e.count⟩
  intro l safe
  unfold Free at safe
  exact (m.fixed _ (by omega) (by omega)).trans (e.fixed _ safe)

theorem step (dim : x.ix 1=N) (p : Cursors x y N k i) :
    ∃ z, Runs body y z (N*(1+3)+2+1) ∧ Cursors x z N k (i+1) := by
  obtain ⟨z,g,r⟩ := RollTally.run y (by decide : 11≠4) (by decide : 1≠4) (by decide) 1
  rw [p.fixed 1 (Or.inl (by decide)),dim] at g r
  refine ⟨_,g.seq (Runs.atom _ (.inc 14)),?_,by change z.mem 0=0;rw [r.mem];exact p.zero,
    fun l safe => by change z.mem l=_;rw [r.mem];exact p.mem l safe,
    (r.fixed _ (by decide) (by decide)).trans p.u,?_,
    (r.fixed _ (by decide) (by decide)).trans p.a,(r.fixed _ (by decide) (by decide)).trans p.b,
    congrArg Nat.succ ((r.fixed _ (by decide) (by decide)).trans p.count)⟩
  · intro l safe
    unfold Free at safe
    simp only [act,setI,put,show l≠14 by omega,ite_false]
    exact (r.fixed _ (by omega) (by omega)).trans (p.fixed _ safe)
  · change z.ix 11=_
    rw [r.acc,p.v,Nat.mul_one,Nat.succ_mul,Nat.add_assoc]

structure Positioned (x y : Tape F) (N k : Nat) : Prop where
  fixed : ∀ l, Free l → y.ix l=x.ix l
  zero : y.mem 0=0
  mem : ∀ l, 2≤l → y.mem l=x.mem l
  u : y.ix 10=x.ix 0+k
  v : y.ix 11=x.ix 3+k*N
  a : y.ix 12=x.ix 7
  b : y.ix 13=x.ix 8
  count : y.ix 14=0

theorem run (dim : x.ix 1=N) (used : x.ix 9=k) :
    ∃ z, Runs cmd x z (cost N k) ∧ Positioned x z N k := by
  obtain ⟨w,e,p⟩ := start x N used
  have f9 : Free 9 := by unfold Free;omega
  obtain ⟨y,g,r⟩ := RollLoops.iterate (n:=k) (i:=14) (j:=9) (body:=body) (k:=N*(1+3)+2+1)
    (fun i z => Cursors x z N k i) p
    (fun _ lt _ h => ⟨by rw [h.count,h.fixed 9 f9,used];exact lt,step dim h⟩)
    (fun _ h => by rw [h.count,h.fixed 9 f9,used];exact Nat.le_refl _)
  refine ⟨_,(e.seq g).seq (Runs.atom _ (.set 14 0)),?_,r.zero,r.mem,r.u,r.v,r.a,r.b,rfl⟩
  intro l safe
  unfold Free at safe
  simp only [act,setI,put,show l≠14 by omega,ite_false]
  exact r.fixed _ safe

#print axioms run
end StencilRankSeek
