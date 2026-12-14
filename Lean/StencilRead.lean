import StencilDirectory
import StencilCellRead
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A fixed-code arbitrary read. The only query-specific inputs are
the row and column handles in 20,21. All four matrix addresses and
all remaining arguments of StencilCellRead are derived by code. -/
namespace StencilRead
open Lean.Grind StencilCode StencilResolve StencilDirectory StencilRankLayout
open StencilModel (src)
open RollCode (Tape pack setI)
open FiveStore (Store)
open ParityCode (Ctrl Input Program Scalars code)
variable {F P : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {N w D i j a b : Nat} {p : Layout} {s : Store F} {t : TensorBlocks.Table}

def prepare := (block left ;;ₜ block right) ;;ₜ resolve
def cmd := (prepare ;;ₜ StencilCellRead.cmd) ;;ₜ .atom (.mov 9 19)
def cost (w : Nat) := 1079*w+36

structure Resolved (p : Layout) (i j a b : Nat) (x y : Tape F) : Prop where
  mem : y.mem=x.mem
  fixed : ∀ k, k<7 ∨ 22≤k → y.ix k=x.ix k
  count : y.ix 19=x.ix 9
  width : y.ix 9=x.ix 5
  u : y.ix 7=urow p i
  v : y.ix 8=p.V+j
  l : y.ix 13=p.l+i
  r : y.ix 18=p.r+j
  aj : y.ix 14=row p a+j
  ij : y.ix 15=row p i+j
  ab : y.ix 16=row p a+b
  ib : y.ix 17=row p i+b

theorem setup (d : Built p x) (pos : 0<p.w) (room : p.N≤64*p.w*p.w)
    (hi : i<p.N) (hj : j<p.N) (ha : a<p.N) (hb : b<p.N)
    (li : x.ix 20=desc p i) (lj : x.ix 21=desc p j)
    (l : x.ix (p.L+i)=row p a) (r : x.ix (p.R+j)=p.C+b) :
    ∃ y, Runs prepare x y (24+1072*p.w) ∧ Resolved p i j a b x y := by
  obtain ⟨u,e,m⟩ := getLeft d hi li l
  have hu : High x u := fun _ h => m.fixed _ (by omega)
  obtain ⟨v,f,n⟩ := getRight d hj hb hu ((m.fixed _ (by omega : 21<7 ∨ 21≤21)).trans lj) r
  have hv : High x v := fun k h =>
    (n.fixed k (by omega) (by omega) (by omega) (by omega)).trans (hu k h)
  have eq (k : Nat) (hk : k=7 ∨ k=9 ∨ 13≤k ∧ k≤17 ∨ k=19) : v.ix k=u.ix k :=
    n.fixed k (by omega) (by omega) (by omega) (by omega)
  have start : Started v (row p a) (row p i) (desc p j+7) (desc p b+7) :=
    ⟨(eq _ (by omega)).trans m.p1,(eq _ (by omega)).trans m.q1,
      (eq _ (by omega)).trans m.p2,(eq _ (by omega)).trans m.q2,n.d1,n.d2⟩
  obtain ⟨y,g,q⟩ := StencilResolve.execute pos room hj hb (d.hops ha) (d.hops hi)
    (d.digits hj) (d.digits hb) hv start
  refine ⟨y,(e.seq f).seq g,q.mem.trans (n.mem.trans m.mem),?_,
    (q.fixed _ (by omega)).trans ((eq _ (by omega)).trans m.cost),
    (q.fixed _ (by omega)).trans ((eq _ (by omega)).trans m.width),
    (q.fixed _ (by omega)).trans ((eq _ (by omega)).trans m.left),
    (q.fixed _ (by omega)).trans n.right,
    (q.fixed _ (by omega)).trans ((eq _ (by omega)).trans m.weight),
    (q.fixed _ (by omega)).trans n.weight,q.p1,q.q1,q.p2,q.q2⟩
  intro k hk
  exact (q.fixed k (by omega)).trans ((n.fixed k (by omega) (by omega) (by omega)
    (by omega)).trans (m.fixed k (by omega)))

omit [DecidableEq F] in
theorem pointers (d : Built (layout t N w D x) x) (live : Live t s N w x)
    (hi : i<N) (hj : j<N)
    (q : Resolved (layout t N w D x) i j (src s.left i) (src s.right j) x y) :
    StencilCellRead.Pointers y s i j := by
  have ha := live.left i hi
  have hb := live.right j hj
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro k lo upper
    have := d.loLeft
    have := d.loRight
    have := d.loA
    have a := q.aj
    have b := q.ij
    have c := q.ab
    have e := q.ib
    have f := q.l
    have g := q.r
    unfold row at *
    have cases : k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rw [q.l,q.mem]; exact (live.leftCoeff i hi).2.2
  · rw [q.aj,q.mem]; exact (live.base _ ha _ hj).2.2
  · rw [q.ij,q.mem]; exact (live.base _ hi _ hj).2.2
  · rw [q.ab,q.mem]; exact (live.base _ ha _ hb).2.2
  · rw [q.ib,q.mem]; exact (live.base _ hi _ hb).2.2
  rw [q.r,q.mem]; exact (live.rightCoeff j hj).2.2

omit [DecidableEq F] in
theorem product (d : Built (layout t N w D x) x) (live : Live t s N w x)
    (hi : i<N) (hj : j<N)
    (q : Resolved (layout t N w D x) i j (src s.left i) (src s.right j) x y) :
    StencilDotRead.Input y w (StencilCellRead.lhs s i) (StencilCellRead.rhs s j)
      (fun k => vcell (layout t N w D x) k j) ∧ 3≤y.ix 7 := by
  have V (k : Nat) : 22≤vcell (layout t N w D x) k j := by
    have := d.loV
    unfold vcell;omega
  have U : 3≤y.ix 7 := by rw [q.u];have := d.loU;unfold urow;omega
  refine ⟨⟨?_,q.width.trans live.factors.inner,by omega,fun k _ => Nat.le_trans
    (by decide : 13≤22) (V k),?_,?_,?_⟩,U⟩
  · rw [q.v];simp [vcell]
  · intro k hk
    rw [q.fixed _ (Or.inr (V k))]
    exact d.column hk hj
  · intro k hk
    rw [q.u,q.mem];exact live.factors.left i hi k hk
  intro k hk
  rw [q.mem];exact live.factors.right k hk j hj

structure Output (s : Store F) (i j : Nat) (x y : Tape F) : Prop where
  read : y.mem 1=FiveStore.eval s i j
  fixed : ∀ k, k<7 ∨ k=9 ∨ 22≤k → y.ix k=x.ix k
  stable : ∀ k, 3≤k → y.mem k=x.mem k

theorem run (d : Built (layout t N w D x) x) (live : Live t s N w x)
    (room : N≤64*w*w) (hi : i<N) (hj : j<N)
    (li : x.ix 20=D+i*9) (lj : x.ix 21=D+j*9) :
    ∃ y, Runs cmd x y (cost w) ∧ Output s i j x y := by
  obtain ⟨z,g,q⟩ := setup d live.positive room hi hj (live.left _ hi) (live.right _ hj)
    li lj (live.rows _ hi) (live.cols _ hj)
  obtain ⟨ins,lo⟩ := product d live hi hj q
  obtain ⟨y,f,e,k,h⟩ := StencilCellRead.execute (pointers d live hi hj q) ins lo live.fit
  change Runs prepare x z (24+1072*w) at g
  refine ⟨_,((g.seq f).seq (Runs.atom y (.mov 9 19))).mono ?_,e,?_,?_⟩
  · unfold cost StencilCellRead.cost StencilDotRead.cost
    omega
  · intro l ok
    by_cases same : l=9
    · subst l
      exact (k 19 (by omega)).trans q.count
    simp only [act,setI,ParityMachine.put,same,if_false]
    exact (k l (by omega)).trans (q.fixed l (by omega))
  intro l hl
  exact (h l hl).trans (congrFun q.mem l)

variable [IntModule P] [LE P] [DecidableLE P]
theorem machine (d : Built (layout t N w D x) x) (live : Live t s N w x)
    (room : N≤64*w*w) (hi : i<N) (hj : j<N)
    (li : x.ix 20=D+i*9) (lj : x.ix 21=D+j*9)
    (sc : Scalars P) (u : Input F P) (ctrl : Ctrl F P) (front back : Program) :
    ∃ y j', ParityRectRun.Segment (code (front++emit cmd front.length++back) sc u)
      (pack ctrl x front.length) (pack ctrl y (front.length+size cmd)) j' ∧
      j'≤cost w ∧ Output s i j x y := by
  obtain ⟨y,e,h⟩ := run d live room hi hj li lj
  obtain ⟨j,g,l⟩ := bounded sc u e ctrl front back
  exact ⟨y,j,g,l,h⟩

#print axioms setup
#print axioms pointers
#print axioms product
#print axioms run
#print axioms machine
end StencilRead
