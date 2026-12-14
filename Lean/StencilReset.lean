import StencilEmit

/-!
A fixed-code row-major sparse reset pass. It traverses the padding at
the end of each product row even when product and base strides differ.
Every pointer dereference, comparison and back edge is charged.
-/
namespace StencilReset
open Lean.Grind ParityMachine StencilModel StencilCode
open RollCode (Tape setI pack)
open FiveStore (Store)
open ParityCode (Ctrl Program Scalars code)

def skip : List Atom := [.inc 11,.inc 20]
def finish : List Atom := [.inc 10,.inc 13,.inc 14]
def close := .loop 11 3 (block skip) ;;ₜ block finish
def row := (StencilBuild.build ;;ₜ StencilEmit.publish) ;;ₜ close
def cmd := block StencilBuild.init ;;ₜ .loop 10 0 row
def program (pc : Nat) := emit cmd pc

def closeCost (N D : Nat) := ((D-N)*(2+2)+1)+3
def rowCost (N D : Nat) := ((3+(N*(6+2)+1)) + (4+(N*(10+2)+1))) + closeCost N D
def cost (N D : Nat) := 6+(N*(rowCost N D+2)+1)

variable {F P : Type} [Field F] [DecidableEq F] {s : Store F} {x y z : Tape F}
  {N D i j d : Nat}

structure Gap (x y : Tape F) (j : Nat) : Prop where
  mem : y.mem=x.mem
  fixed : ∀ k, k≠11 → k≠20 → y.ix k=x.ix k
  col : y.ix 11=x.ix 11+j
  prod : y.ix 20=x.ix 20+j

theorem advance (r : Gap x y j) :
    ∃ z, Runs (block skip) y z 2 ∧ Gap x z (j+1) := by
  refine ⟨_,straight y skip,r.mem,?_,congrArg Nat.succ r.col,congrArg Nat.succ r.prod⟩
  intro k m n
  simp only [skip,after,act,setI,put,m,n,ite_false]
  exact r.fixed _ m n

theorem gap (a : Input s N D x) (r : StencilEmit.Filled s N D x y i N) :
    ∃ z, Runs (.loop 11 3 (block skip)) y z ((D-N)*(2+2)+1) ∧ Gap y z (D-N) := by
  have le := a.wide
  have stride := (r.index 3 (Or.inl (by decide))).trans a.stride
  have start : Gap y y 0 := ⟨rfl,fun _ _ _ => rfl,rfl,rfl⟩
  exact iterate (fun j z => Gap y z j) start
    (fun _ lt _ h => ⟨by rw [h.col,h.fixed 3 (by decide) (by decide),r.atCol,stride];omega,
      advance h⟩)
    (fun _ h => by rw [h.col,h.fixed 3 (by decide) (by decide),r.atCol,stride];omega)

theorem next (a : Input s N D x) (r : StencilEmit.Filled s N D x y i N) :
    ∃ z, Runs close y z (closeCost N D) ∧ Row s N D x z (i+1) := by
  obtain ⟨w,f,g⟩ := gap a r
  have le := a.wide
  refine ⟨_,f.seq (straight w finish),⟨?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k safe
    unfold Free at safe
    simp only [finish,after,act,setI,put,show k≠10 by omega,show k≠13 by omega,
      show k≠14 by omega,ite_false]
    exact (g.fixed k (by omega) (by omega)).trans (r.index k safe)
  · intro k pos lt
    change w.mem k=x.mem k
    rw [g.mem];exact r.stable k pos lt
  · exact congrArg Nat.succ ((g.fixed _ (by decide) (by decide)).trans r.atRow)
  · rw [Nat.succ_mul,←Nat.add_assoc]
    exact (g.fixed _ (by decide) (by decide)).trans r.base
  · exact congrArg Nat.succ ((g.fixed _ (by decide) (by decide)).trans r.left)
  · exact congrArg Nat.succ ((g.fixed _ (by decide) (by decide)).trans r.rowPtr)
  · change w.ix 20=_
    rw [g.prod,r.product,Nat.succ_mul]
    omega
  · rw [Nat.succ_mul,←Nat.add_assoc]
    exact (g.fixed _ (by decide) (by decide)).trans r.dest
  · intro u hu v hv
    change w.mem _=_
    rw [g.mem]
    by_cases eq : u=i
    · subst u;exact r.current v hv
    exact r.done u (by omega) v hv

theorem one (a : Input s N D x) (hi : i<N) (r : Row s N D x y i) :
    ∃ z, Runs row y z (rowCost N D) ∧ Row s N D x z (i+1) := by
  obtain ⟨w,e,b⟩ := StencilBuild.execute a hi r
  obtain ⟨u,f,c⟩ := StencilEmit.execute a hi b
  obtain ⟨z,g,t⟩ := next a c
  exact ⟨z,(e.seq f).seq g,t⟩

theorem execute (a : Input s N D x) :
    ∃ y, Runs cmd x y (cost N D) ∧ Row s N D x y N := by
  obtain ⟨z,e,r⟩ := StencilBuild.start x s N D
  obtain ⟨y,g,l⟩ := iterate (i:=10) (j:=0) (k:=rowCost N D) (n:=N) (body:=row)
    (fun i w => Row s N D x w i) r
    (fun _ hi _ h => ⟨by rw [h.atRow,h.index _ (Or.inl (by decide)),a.dim];exact hi,
      one a hi h⟩)
    (fun _ h => by rw [h.atRow,h.index _ (Or.inl (by decide)),a.dim];exact Nat.le_refl _)
  exact ⟨y,e.seq g,l⟩

def factor (d : Nat) := 4*d+42

theorem charged (pos : 0<N) (bound : D≤d*N) : cost N D ≤ factor d * N^2 := by
  have cap : rowCost N D+2 ≤ (4*d+35)*N := by
    unfold rowCost closeCost
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have amount := Nat.mul_le_mul_left N cap
  have positive : 1≤N^2 := Nat.pow_pos pos
  rw [Nat.mul_left_comm N (4*d+35),←Nat.pow_two] at amount
  rw [Nat.add_mul] at amount
  rw [cost,factor,Nat.add_mul]
  omega

theorem machine [IntModule P] [LE P] [DecidableLE P]
    (a : Input s N D x) (pos : 0<N) (bound : D≤d*N)
    (sc : Scalars P) (u : ParityCode.Input F P) (ctrl : Ctrl F P) (front back : Program) :
    ∃ y k, ParityRectRun.Segment (code (front ++ program front.length ++ back) sc u)
      (pack ctrl x front.length) (pack ctrl y (front.length+size cmd)) k ∧
      k ≤ factor d*N^2 ∧ Row s N D x y N ∧
      ∀ i, i<N → ∀ j, j<N →
        y.mem (x.ix 9+i*N+j) = (FiveStore.reset s).base i j := by
  obtain ⟨y,g,r⟩ := execute a
  obtain ⟨k,seg,lim⟩ := bounded sc u g ctrl front back
  exact ⟨y,k,seg,Nat.le_trans lim (charged pos bound),r,r.done⟩

#print axioms execute
#print axioms charged
#print axioms machine
end StencilReset
