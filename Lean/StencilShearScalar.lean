import StencilShearModel

/-! The numeric part of a singleton graft. Two actual indexed queries
provide the pivot and target. The pivot inverse is held at the current
allocation frontier across the second query. It never occupies a live
factor, a cache link or a caller-owned word. -/
namespace StencilShearScalar
open Lean.Grind StencilCode StencilPort StencilRelink StencilShearModel
  StencilIndexState ParityMachine
open RollCode (Tape setI setF)
open TensorBlocks (Table)
open FiveStore (Store)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {s : Store F} {t : Table} {N w D d r i k : Nat} {col : Bool}

def Saved (k : Nat) := k<7 ∨ k=9 ∨ 22≤k
structure Preserve (x y : Tape F) : Prop where
  fixed : ∀ k, Saved k → y.ix k=x.ix k
  mem : ∀ k, 3≤k → k<x.ix 2 → y.mem k=x.mem k

omit [Field F] [DecidableEq F] in
theorem Preserve.trans (a : Preserve x y) (b : Preserve y z) : Preserve x z :=
  ⟨fun _ h => (b.fixed _ h).trans (a.fixed _ h),
    fun _ h l => (b.mem _ h (by rw [a.fixed _ (by unfold Saved;decide)];exact l)).trans
      (a.mem _ h l)⟩

omit [DecidableEq F] in
theorem Preserve.live (p : Preserve x y) (b : Buffer t s N w D x) : Buffer t s N w D y := by
  have l := b.live
  have := (headroom t).1
  have := l.free
  have := l.apart
  have := b.directory.eligible.1
  have := b.directory.eligible.2.1
  let z := {x with mem := put x.mem 2 (y.mem 2)}
  have old : StencilIndexLive.Kept t N x z := by
    refine ⟨fun _ _ => rfl,?_⟩
    intro k hi
    simp [z,put,show k≠2 by omega]
  have keep : StencilQuiet.Hold z y := by
    refine ⟨fun _ h => p.fixed _ (by unfold Saved;unfold StencilQuiet.Fixed at h;omega),?_⟩
    intro k h lt
    change k<x.ix 2 at lt
    by_cases eq : k=2
    · subst k;simp [z,put]
    simp [z,put,eq,p.mem _ (by omega : 3≤k) lt]
  exact ⟨keep.live (old.live l),b.directory.keep (fun _ h => p.fixed _ (by unfold Saved;omega)),
    by rw [p.fixed _ (by unfold Saved;omega)];exact b.ptr,b.small⟩

omit [DecidableEq F] in
theorem Preserve.frame (p : Preserve x y) (b : Buffer t s N w D x) : Frame t N D x y := by
  have := (headroom t).1
  have := b.live.free
  have := b.live.apart
  have := b.ptr
  have := b.live.order.base
  have := b.live.order.left
  have := b.live.order.right
  have := b.live.factors.leftSpace
  have := StencilBufferIO.floor t
  exact ⟨Nat.le_of_eq (p.fixed _ (by unfold Saved;omega)).symm,
    fun _ _ _ => p.mem _ (by omega) (by omega),
    ⟨p.fixed _ (by unfold Saved;omega),p.fixed _ (by unfold Saved;omega)⟩,
    fun _ _ _ => p.fixed _ (by unfold Saved;omega),
    Nat.le_of_eq (p.fixed _ (by unfold Saved;omega)).symm⟩

def route (col : Bool) (k : Nat) : List Atom :=
  if col then [.mov 20 23,.mov 21 k] else [.mov 20 k,.mov 21 23]
def readCell (t : Table) (col : Bool) (k : Nat) :=
  block (route col k) ;;ₜ StencilRawRead.cmd t

theorem read (col : Bool) (b : Buffer t s N w D x) (room : N≤64*w*w)
    (hk : 22≤k) (li : x.ix k=i) (lr : x.ix 23=r) (hi : i<N) (hr : r<N) :
    ∃ y, Runs (readCell t col k) x y (2+StencilRawRead.cost t w) ∧
      Preserve x y ∧ y.mem 1=entry s col i r ∧ ∀ j, 3≤j → y.mem j=x.mem j := by
  let z := after x (route col k)
  have f : Runs (block (route col k)) x z 2 := by cases col <;> exact straight x _
  have zm : z.mem=x.mem := by cases col <;> rfl
  have p : Preserve x z := by
    refine ⟨?_,fun j _ _ => congrFun zm j⟩
    intro j h
    unfold Saved at h
    cases col <;> simp [z,route,after,act,setI,put,show j≠20 by omega,show j≠21 by omega]
  have left : z.ix 20=if col then r else i := by
    cases col <;> simp [z,route,after,act,setI,put,li,lr]
  have right : z.ix 21=if col then i else r := by
    cases col <;> simp [z,route,after,act,setI,put,li,lr,show k≠20 by omega]
  have bz := p.live b
  obtain ⟨y,e,out,_,_⟩ := StencilRawRead.run bz.directory bz.live room
    (by rw [left];split <;> assumption) (by rw [right];split <;> assumption)
  refine ⟨y,f.seq e,p.trans ⟨out.fixed,fun _ h _ => out.stable _ h⟩,?_,
    fun _ h => (out.stable _ h).trans (congrFun zm _)⟩
  rw [out.read,left,right]
  cases col <;> rfl

def save : Cmd := .part (.gates 1 [.inv 1]) ;;ₜ .part (.atom .zero) ;;ₜ .part (.atom (.store 2 1))
def divide : Cmd := .atom (.set 10 1) ;;ₜ .atom (.mul 10 2) ;;ₜ
  .part (.gates 1 [.minus 0 0,.minus 1 0])

theorem saveInv (nz : x.mem 1≠0) (_big : 3≤x.ix 2) :
    ∃ y, Runs save x y 3 ∧ Preserve x y ∧ y.mem (x.ix 2)=(x.mem 1)⁻¹ := by
  let z := setF x 1 ((x.mem 1)⁻¹)
  have run : RollCode.Eval (.gates 1 [.inv 1]) x z 1 := by
    apply RollCode.Eval.gates (f:=put x.mem 1 ((x.mem 1)⁻¹))
    simp [TensorTape.run,TensorTape.eval,nz]
  refine ⟨_,⟨_,.seq (.part run) (.seq (.part (.atom _ .zero)) (.part (.atom _ (.store 2 1)))),
    Nat.le_refl _⟩,⟨fun _ _ => rfl,?_⟩,?_⟩
  · intro j l h
    simp [z,RollCode.act,setF,put,show j≠x.ix 2 by omega,show j≠0 by omega,show j≠1 by omega]
  simp only [z,RollCode.act,setF,put,Nat.reduceEqDiff,ite_true,ite_false]
  grind

theorem ratio (x : Tape F) :
    ∃ y, Runs divide x y 4 ∧ Preserve x y ∧ y.mem 2= -(x.mem 1)*x.mem (x.ix 2) := by
  let z := act (act x (.set 10 1)) (.mul 10 2)
  let f := put (put z.mem 1 (z.mem 0-z.mem 0)) 2 (z.mem 0-z.mem 0-z.mem 0)
  have g : RollCode.Eval (.gates 1 [.minus 0 0,.minus 1 0]) z {z with mem := f} 2 := by
    apply RollCode.Eval.gates (f:=f)
    simp [TensorTape.run,TensorTape.eval,f,put]
  refine ⟨_,⟨_,.seq (.atom _ (.set 10 1)) (.seq (.atom _ (.mul 10 2)) (.part g)),
    Nat.le_refl _⟩,⟨?_,?_⟩,?_⟩
  · intro j h
    unfold Saved at h
    simp [z,act,setI,setF,put,show j≠10 by omega]
  · intro j l _
    simp [z,f,act,setI,setF,put,show j≠0 by omega,show j≠1 by omega,show j≠2 by omega]
  simp only [z,f,act,setI,setF,put,Nat.reduceEqDiff,ite_true,ite_false]
  grind

structure Labels (x : Tape F) (d r i : Nat) : Prop where
  source : x.ix 22=d
  line : x.ix 23=r
  target : x.ix 24=i

omit [Field F] [DecidableEq F] in
theorem Labels.keep (h : Labels x d r i) (f : Preserve x y) : Labels y d r i :=
  ⟨(f.fixed _ (by unfold Saved;decide)).trans h.source,
    (f.fixed _ (by unfold Saved;decide)).trans h.line,(f.fixed _ (by unfold Saved;decide)).trans h.target⟩

def cmd (t : Table) (col : Bool) :=
  ((readCell t col 22 ;;ₜ save) ;;ₜ readCell t col 24) ;;ₜ divide
def fee (t : Table) (w : Nat) :=
  ((2+StencilRawRead.cost t w+3)+(2+StencilRawRead.cost t w))+4

theorem run (b : Buffer t s N w D x) (room : N≤64*w*w) (guard : Guard s col d r i)
    (h : Labels x d r i) (hd : d<N) (hr : r<N) (hi : i<N) :
    ∃ y, Runs (cmd t col) x y (fee t w) ∧ Preserve x y ∧ y.mem 2=gain s col d r i := by
  obtain ⟨a,e,f,val,_⟩ := read col b room (by decide) h.source h.line hd hr
  have pos := StencilBufferIO.floor t
  have free := b.live.factors.reserve
  have ap := f.fixed 2 (by unfold Saved;decide)
  obtain ⟨z,g,k,inverse⟩ := saveInv (x:=a) (by rw [val];exact guard.pivot) (by omega)
  have j := f.trans k
  have h' := h.keep j
  obtain ⟨u,r1,l,v,m⟩ := read col (j.live b) room (by decide) h'.target h'.line hi hr
  obtain ⟨y,r2,w',q⟩ := ratio u
  have zp := k.fixed 2 (by unfold Saved;decide)
  have up := l.fixed 2 (by unfold Saved;decide)
  refine ⟨y,((e.seq g).seq r1).seq r2,(j.trans l).trans w',?_⟩
  rw [q,v,up,zp,m _ (by omega),inverse,val,gain,Field.div_eq_mul_inv]

#print axioms Preserve.live
#print axioms saveInv
#print axioms ratio
#print axioms run
end StencilShearScalar
