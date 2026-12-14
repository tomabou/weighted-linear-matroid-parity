import RollExpandHead
import RollRowInputs
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Input ABI for compact, conventional row-major rectangles.
0 left pointer; 1 N; 2 free pointer; 3 right pointer; 4,5,6 logical
dimensions m,u,l. Arguments may overlap each other but precede the
allocation pointer, and may be empty. There is no input zero band. -/
namespace RollRowSetup
open Lean.Grind RollCode RollBlocks TensorBlocks TensorKernel ParityMachine
  FiveBoundTensor RollRowInputs

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {t : Table} {N m u l h : Nat} {v : Data F}

structure Entry (t : Table) (N m u l : Nat) (v : Data F) (x : Tape F) : Prop where
  dim : x.ix 1=N
  rows : x.ix 4=m
  inner : x.ix 5=u
  cols : x.ix 6=l
  reserve : RollRoute.reserve t≤x.ix 2
  leftLo : 2≤x.ix 0
  rightLo : 2≤x.ix 3
  leftSpace : x.ix 0+m*u≤x.ix 2
  rightSpace : x.ix 3+u*l≤x.ix 2
  left : ∀ i, i<m → ∀ j, j<u → x.mem (x.ix 0+i*u+j)=v (false,i,j)
  right : ∀ i, i<u → ∀ j, j<l → x.mem (x.ix 3+i*l+j)=v (true,i,j)

def switch :=
  .atom (.mov 14 8) ;;ₛ .atom (.mov 8 9) ;;ₛ .atom (.mov 9 14) ;;ₛ
    .atom (.mov 0 11) ;;ₛ .atom (.mov 6 12) ;;ₛ .atom (.mov 7 13) ;;ₛ .atom (.mov 11 2)

def publish :=
  .atom (.mov 0 10) ;;ₛ .atom (.mov 1 11) ;;ₛ .atom (.mov 4 11) ;;ₛ .atom (.mov 5 2)

def first (t : Table) := (RollExpandHead.cmd t ;;ₛ RollExpand.cmd) ;;ₛ switch
def cmd (t : Table) := (first t ;;ₛ RollExpand.cmd) ;;ₛ publish
def factor (t : Table) := RollExpandHead.factor t+47
def fee (t : Table) (h : Nat) := factor t*(h+1)*(area t)^h

structure Switched (x y : Tape F) : Prop where
  src : y.ix 0=x.ix 11
  dest : y.ix 2=x.ix 2
  depth : y.ix 3=x.ix 3
  rows : y.ix 6=x.ix 12
  cols : y.ix 7=x.ix 13
  thin : y.ix 8=x.ix 9
  wide : y.ix 9=x.ix 8
  prev : y.ix 10=x.ix 10
  mid : y.ix 11=x.ix 2
  mem : y.mem=x.mem
  high : ∀ i, 18≤i → y.ix i=x.ix i

theorem turn (x : Tape F) : ∃ y, Runs switch x y 7 ∧ Switched x y := by
  refine ⟨_,(Runs.atom _ (.mov 14 8)).seq ((Runs.atom _ (.mov 8 9)).seq
    ((Runs.atom _ (.mov 9 14)).seq ((Runs.atom _ (.mov 0 11)).seq
      ((Runs.atom _ (.mov 6 12)).seq ((Runs.atom _ (.mov 7 13)).seq
      (Runs.atom _ (.mov 11 2))))))),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i hi
  simp only [act,setI,put]
  grind

structure Stage (t : Table) (h m u l : Nat) (v : Data F) (x y : Tape F) : Prop where
  src : y.ix 0=x.ix 3
  dest : y.ix 2=x.ix 2+(area t)^h
  depth : y.ix 3=h
  rows : y.ix 6=u
  cols : y.ix 7=l
  thin : y.ix 8=t.b^h
  wide : y.ix 9=t.d^h
  prev : y.ix 10=x.ix 2
  mid : y.ix 11=y.ix 2
  left : Matrix y t.d t.b h (x.ix 2) (fun z => padded v m u l (false,z))
  stable : ∀ i, 2≤i → i<x.ix 2 → y.mem i=x.mem i
  high : ∀ i, 18≤i → y.ix i=x.ix i

theorem begin (e : Entry t N m u l v x) (level : h=depth t.d N)
    (hm : m≤t.d^h) (hu : u≤t.b^h) :
    ∃ y, Runs (first t) x y (RollExpandHead.fee t h+18*(area t)^h+7) ∧
      Stage t h m u l v x y := by
  obtain ⟨w,a,p⟩ := RollExpandHead.run t x
  rw [e.dim,←level] at a p
  have rows := p.rows.trans e.rows
  have cols := p.inner.trans e.inner
  have input : RollExpand.Input w :=
    ⟨by rw [p.left];exact e.leftLo,by rw [p.left,p.alloc,rows,cols];exact e.leftSpace,
     by rw [rows,p.wide];exact hm,by rw [cols,p.thin];exact hu,
     by rw [p.wide,p.thin];exact ⟨Nat.pow_pos (by have := t.wide;omega),Nat.pow_pos t.thin⟩⟩
  obtain ⟨z,b,q⟩ := RollExpand.run input
  have len : w.ix 8*w.ix 9=(area t)^h := by rw [p.wide,p.thin,←Nat.mul_pow];rfl
  rw [len] at b
  obtain ⟨y,c,r⟩ := turn z
  have keep (i : Nat) (hi : 8≤i) : z.ix i=w.ix i :=
    q.fixed _ (by unfold RollBand.free;omega) (by omega)
  refine ⟨y,(a.seq b).seq c,r.src.trans ((keep 11 (by decide)).trans p.right),?_,
    r.depth.trans ((q.fixed _ (by unfold RollBand.free;omega) (by decide)).trans p.height),
    r.rows.trans ((keep 12 (by decide)).trans (p.inner2.trans e.inner)),
    r.cols.trans ((keep 13 (by decide)).trans (p.cols.trans e.cols)),
    r.thin.trans ((keep 9 (by decide)).trans p.thin),
    r.wide.trans ((keep 8 (by decide)).trans p.wide),
    r.prev.trans ((keep 10 (by decide)).trans p.dest),r.mid.trans r.dest.symm,?_,?_,?_⟩
  · rw [r.dest,q.dest,len,p.alloc]
  · constructor
    intro i hi j hj
    have d := q.data i (by rw [p.wide];exact hi) j (by rw [p.thin];exact hj)
    rw [p.alloc,p.left,rows,cols,p.thin,p.mem] at d
    rw [r.mem,d]
    simp only [padded,domain,Bool.false_eq_true,if_false,grid_mem]
    split
    · next bounds => exact e.left _ bounds.1 _ bounds.2
    rfl
  · intro i lo lt
    rw [r.mem,q.stable i lo (by rw [p.alloc];exact lt),p.mem]
  intro i hi
  exact (r.high i hi).trans ((keep i (by omega)).trans (p.high i hi))

theorem estimate (t : Table) (h : Nat) :
    (RollExpandHead.fee t h+18*(area t)^h+7)+18*(area t)^h+4 ≤ fee t h := by
  have one : 0 < (area t)^h := Nat.pow_pos (areaPos t)
  have le : (area t)^h ≤ (h+1)*(area t)^h := Nat.le_mul_of_pos_left ((area t)^h) (Nat.succ_pos h)
  unfold fee factor RollExpandHead.fee
  rw [Nat.add_mul (RollExpandHead.factor t) 47,Nat.add_mul _ (47*_),Nat.mul_assoc 47]
  omega

structure Result (t : Table) (h : Nat) (p : Data F) (x y : Tape F) : Prop where
  input : RollRowInputs.Input t h p y
  stride : y.ix 9=t.d^h
  alloc : x.ix 2≤y.ix 2
  stable : ∀ i, 2≤i → i<x.ix 2 → y.mem i=x.mem i
  high : ∀ i, 18≤i → y.ix i=x.ix i

theorem execute (e : Entry t N m u l v x) (level : h=depth t.d N)
    (hm : m≤t.d^h) (hu : u≤t.b^h) (hl : l≤t.d^h) :
    ∃ y, Runs (cmd t) x y (fee t h) ∧ Result t h (padded v m u l) x y := by
  obtain ⟨w,a,p⟩ := begin e level hm hu
  have reserve := e.reserve
  have start := p.dest
  have lo := e.rightLo
  have space := e.rightSpace
  have bound := RollRowRoute.floor t
  have input : RollExpand.Input w :=
    ⟨by rw [p.src];exact lo,by rw [p.src,p.rows,p.cols];omega,
     by rw [p.rows,p.thin];exact hu,by rw [p.cols,p.wide];exact hl,
     by rw [p.wide,p.thin];exact ⟨Nat.pow_pos t.thin,Nat.pow_pos (by have := t.wide;omega)⟩⟩
  obtain ⟨z,b,q⟩ := RollExpand.run input
  have len : w.ix 8*w.ix 9=(area t)^h := by
    rw [p.wide,p.thin,Nat.mul_comm,←Nat.mul_pow];rfl
  rw [len] at b
  let y := act (act (act (act z (.mov 0 10)) (.mov 1 11)) (.mov 4 11)) (.mov 5 2)
  have c : Runs publish z y 4 := (Runs.atom _ _).seq
    ((Runs.atom _ _).seq ((Runs.atom _ _).seq (Runs.atom _ _)))
  have keep (i : Nat) (hi : 8≤i) : z.ix i=w.ix i :=
    q.fixed _ (by unfold RollBand.free;omega) (by omega)
  have first : y.ix 0=x.ix 2 := (keep 10 (by decide)).trans p.prev
  have mid : y.ix 4=w.ix 2 := (keep 11 (by decide)).trans p.mid
  have limit : y.ix 2=w.ix 2+(area t)^h := by change z.ix 2=_;rw [q.dest,len]
  refine ⟨y,(((a.seq b).seq c).mono (estimate t h)),?_,
    (keep 9 (by decide)).trans p.wide,by omega,?_,?_⟩
  · refine ⟨(q.fixed 3 (by unfold RollBand.free;omega) (by decide)).trans p.depth,
      by rw [first];exact reserve,?_,?_,by rw [mid];omega,?_,Nat.le_refl _,?_,?_⟩
    · change y.ix 4=_
      rw [mid,start,first]
    · change y.ix 4≤y.ix 2
      omega
    · change y.ix 2=_
      rw [limit,mid]
    · apply p.left.transport first
      intro i low lt
      change i<x.ix 2+(area t)^h at lt
      exact q.stable i (by omega) (by omega)
    constructor
    intro i hi j hj
    have d := q.data i (by rw [p.thin];exact hi) j (by rw [p.wide];exact hj)
    rw [p.src,p.rows,p.cols,p.wide] at d
    rw [mid]
    change z.mem _=_
    rw [d]
    simp only [padded,domain,if_true,grid_mem]
    split
    · next bounds =>
        have ix := RollLayer.address bounds.1 bounds.2
        rw [p.stable _ (by omega) (by omega)]
        exact e.right _ bounds.1 _ bounds.2
    rfl
  · intro i low lt
    exact (q.stable i low (by omega)).trans (p.stable i low lt)
  intro i hi
  have stable : y.ix i=z.ix i := by
    simp only [y,act,setI,put]
    grind
  exact stable.trans ((keep i (by omega)).trans (p.high i hi))

#print axioms turn
#print axioms begin
#print axioms estimate
#print axioms execute
end RollRowSetup
