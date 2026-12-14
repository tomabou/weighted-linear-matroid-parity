import StencilRankLayout
import StencilResolve
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Physical directory for arbitrary O(w) reads. Each descriptor has nine
integer words. Selector addresses (not selected data) and cache-to-word
links avoid invalidating the directory when the sparse owners change.
The stride links are on the index tape at the corresponding field
addresses; no field storage is overwritten.
-/
namespace StencilDirectory
open Lean.Grind StencilCode StencilResolve StencilPort StencilModel ParityMachine
open RollCode (Tape setI)

structure Layout where
  N : Nat
  w : Nat
  A : Nat
  U : Nat
  V : Nat
  l : Nat
  r : Nat
  L : Nat
  R : Nat
  C : Nat
  D : Nat

def desc (p : Layout) (i : Nat) := p.D+i*9
def row (p : Layout) (i : Nat) := p.A+i*p.N
def urow (p : Layout) (i : Nat) := p.U+i*p.w
def vcell (p : Layout) (i j : Nat) := p.V+i*p.N+j

variable {F : Type} {x y : Tape F} {p : Layout} {i j : Nat}

def layout (t : TensorBlocks.Table) (N w D : Nat) (x : Tape F) : Layout :=
  let H := header t
  ⟨N,w,x.ix (H+1),x.ix 0,x.ix 3,x.ix (H+2),x.ix (H+3),
    x.ix (H+4),x.ix (H+5),x.ix (H+6),D⟩

structure Node (p : Layout) (x : Tape F) (i : Nat) : Prop where
  u : x.ix (desc p i)=urow p i
  lc : x.ix (desc p i+1)=p.l+i
  base : x.ix (desc p i+2)=row p i
  lp : x.ix (desc p i+3)=p.L+i
  rc : x.ix (desc p i+4)=p.r+i
  v : x.ix (desc p i+5)=p.V+i
  rp : x.ix (desc p i+6)=p.R+i
  quotient : x.ix (desc p i+7)=i/p.w
  remainder : x.ix (desc p i+8)=i%p.w
  cache : x.ix (p.C+i)=desc p i+7

structure Built (p : Layout) (x : Tape F) : Prop where
  loD : 22≤p.D
  loL : 22≤p.L
  loR : 22≤p.R
  loC : 22≤p.C
  loU : 22≤p.U
  loV : 22≤p.V
  loA : 22≤p.A
  loLeft : 22≤p.l
  loRight : 22≤p.r
  nodes : ∀ i, i<p.N → Node p x i
  base : ∀ j, j<p.N*p.N → x.ix (p.A+j)=p.A+j+p.w
  vertical : ∀ k, k<p.w*p.N → x.ix (p.V+k)=p.V+k+p.N

theorem Built.hops (b : Built p x) (hi : i<p.N) : Hops x (row p i) p.N p.w := by
  have := b.loA
  unfold row
  refine ⟨by omega,?_⟩
  intro j hj
  rw [Nat.add_assoc p.A,b.base _ (RollLayer.address hi hj),Nat.add_assoc p.A]

theorem Built.digits (b : Built p x) (hi : i<p.N) : Digits x (desc p i+7) i p.w := by
  have := b.loD
  exact ⟨by unfold desc;omega,(b.nodes i hi).quotient,(b.nodes i hi).remainder⟩

theorem Built.column (b : Built p x) (hi : i<p.w) (hj : j<p.N) :
    x.ix (vcell p i j)=vcell p (i+1) j := by
  unfold vcell
  rw [Nat.add_assoc p.V,b.vertical _ (RollLayer.address hi hj),Nat.succ_mul]
  omega

def left : List Atom :=
  [.mov 19 9,.mov 9 5,.get 7 20,.inc 20,.get 13 20,.inc 20,.get 15 20,.inc 20,
   .get 14 20,.get 14 14,.mov 16 14,.mov 17 15]

def right : List Atom :=
  [.inc 21,.inc 21,.inc 21,.inc 21,.get 18 21,.inc 21,.get 8 21,.inc 21,
   .get 12 21,.get 12 12,.get 12 12,.inc 21]

structure Left (p : Layout) (i a : Nat) (x y : Tape F) : Prop where
  mem : y.mem=x.mem
  fixed : ∀ k, k<7 ∨ 21≤k → y.ix k=x.ix k
  left : y.ix 7=urow p i
  width : y.ix 9=x.ix 5
  cost : y.ix 19=x.ix 9
  weight : y.ix 13=p.l+i
  p1 : y.ix 14=row p a
  q1 : y.ix 15=row p i
  p2 : y.ix 16=row p a
  q2 : y.ix 17=row p i

structure Right (p : Layout) (j b : Nat) (x y : Tape F) : Prop where
  mem : y.mem=x.mem
  fixed : ∀ k, k≠21 → k≠18 → k≠8 → k≠12 → y.ix k=x.ix k
  right : y.ix 8=p.V+j
  weight : y.ix 18=p.r+j
  d1 : y.ix 21=desc p j+7
  d2 : y.ix 12=desc p b+7

private theorem clear {k : Nat} (lo : 22≤k) :
    k≠0 ∧ k≠1 ∧ k≠2 ∧ k≠3 ∧ k≠4 ∧ k≠5 ∧ k≠6 ∧ k≠7 ∧ k≠8 ∧ k≠9 ∧ k≠10 ∧ k≠11 ∧ k≠12 ∧ k≠13 ∧ k≠14 ∧ k≠15 ∧ k≠16 ∧ k≠17 ∧ k≠18 ∧ k≠19 ∧ k≠20 ∧ k≠21 := by omega

variable [Field F] [DecidableEq F]

set_option maxHeartbeats 1200000 in
theorem getLeft {a : Nat} (d : Built p x) (hi : i<p.N) (load : x.ix 20=desc p i)
    (owner : x.ix (p.L+i)=row p a) :
    ∃ y, Runs (block left) x y 12 ∧ Left p i a x y := by
  have lo : 22≤desc p i := by have := d.loD;unfold desc;omega
  have l := d.loL
  have g := d.nodes i hi
  have clearD := clear lo
  have clearL := clear (show 22≤p.L+i by omega)
  refine ⟨_,straight x _,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [left,after,act,setI,put,if_true,if_false,Nat.reduceEqDiff,
      load,g.u,g.lc,g.base,g.lp,owner,clearD,clearL]
  all_goals intros;grind

set_option maxHeartbeats 1200000 in
theorem getRight {b : Nat} (d : Built p x) (hj : j<p.N) (hb : b<p.N) (h : High x y)
    (load : y.ix 21=desc p j) (owner : x.ix (p.R+j)=p.C+b) :
    ∃ z, Runs (block right) y z 12 ∧ Right p j b y z := by
  have lo : 22≤desc p j := by have := d.loD;unfold desc;omega
  have r := d.loR
  have c := d.loC
  have g := d.nodes j hj
  have clearD := clear lo
  have clearR := clear (show 22≤p.R+j by omega)
  have clearC := clear (show 22≤p.C+b by omega)
  have rc := (h (desc p j+4) (by omega)).trans g.rc
  have v := (h (desc p j+5) (by omega)).trans g.v
  have rp := (h (desc p j+6) (by omega)).trans g.rp
  have own := (h (p.R+j) (by omega)).trans owner
  have ptr := (h (p.C+b) (by omega)).trans (d.nodes b hb).cache
  refine ⟨_,straight y _,rfl,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [right,after,act,setI,put,if_true,if_false,Nat.reduceEqDiff,
      load,rc,v,rp,own,ptr,clearD,clearR,clearC]
  all_goals intros;grind

#print axioms Built.column
#print axioms getLeft
#print axioms getRight
end StencilDirectory
