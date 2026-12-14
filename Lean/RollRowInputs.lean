import RollRowRoute
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Compile both input reorderings without touching any live scalar data.
The two argument intervals need not be adjacent. The left packed vector
stays live through the second reordering. End result is exactly the
mixed-digit ABI expected by the fixed tensor engine.
-/
namespace RollRowInputs
open Lean.Grind RollCode RollBlocks RollRowRoute TensorBlocks

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F} {t : Table}
  {a b h n : Nat} {p : Data F}

structure Matrix (x : Tape F) (a b h start : Nat) (p : Cell → F) : Prop where
  read : ∀ i, i<a^h → ∀ j, j<b^h → x.mem (start+i*b^h+j)=p (i,j)

omit [Field F] [DecidableEq F] in
theorem Matrix.transport {v : Cell → F} {s r : Nat} (m : Matrix x a b h s v)
    (eq : r=s)
    (stable : ∀ i, s≤i → i<s+(a*b)^h → y.mem i=x.mem i) :
    Matrix y a b h r v := by
  subst r
  constructor
  intro i hi j hj
  have index := RollLayer.address hi hj
  rw [←Nat.mul_pow] at index
  rw [stable _ (by omega) (by omega)]
  exact m.read i hi j hj

theorem convert (pa : 0<a) (pb : 0<b) (depth : x.ix 10=h)
    (s : RollSwap.Vector x ((a*b)^h)) {v : Cell → F} (m : Matrix x a b h (x.ix 0) v) :
    ∃ y, Runs (RollLayoutCode.pack a b) x y (RollLayoutCode.fee a b h) ∧
      RollPass.Saved x y ∧ RollSwap.Vector y ((a*b)^h) ∧
      ∀ i, i<(a*b)^h → y.mem (y.ix 0+i)=v (RollPad.cell a b h i) := by
  obtain ⟨y,e,r,g,w⟩ := RollLayoutCode.forward pa pb s depth
  refine ⟨y,e,r,g,?_⟩
  intro i hi
  obtain ⟨inside,back⟩ := (RollPad.layout pa pb h).2 i hi
  obtain ⟨u,t⟩ := grid_mem.mp inside
  exact (congrArg (fun k => y.mem (y.ix 0+k)) back.symm).trans
    ((w _ u _ t).trans (m.read _ u _ t))

structure Input (t : Table) (h : Nat) (p : Data F) (x : Tape F) : Prop where
  depth : x.ix 3=h
  leftLo : RollRoute.reserve t ≤ x.ix 0
  leftDim : x.ix 1=x.ix 0+(area t)^h
  leftSpace : x.ix 1≤x.ix 2
  rightLo : RollRoute.reserve t ≤ x.ix 4
  rightDim : x.ix 5=x.ix 4+(area t)^h
  rightSpace : x.ix 5≤x.ix 2
  left : Matrix x t.d t.b h (x.ix 0) (fun z => p (false,z))
  right : Matrix x t.b t.d h (x.ix 4) (fun z => p (true,z))

def before (t : Table) :=
  (openFirst (bank t) ;;ₛ RollLayoutCode.pack t.d t.b) ;;ₛ openSecond (bank t)
def cmd (t : Table) :=
  (before t ;;ₛ RollLayoutCode.pack t.b t.d) ;;ₛ openMatrix (bank t) (RollRoute.base t)
def beforeCost (t : Table) (h : Nat) := (5+RollLayoutCode.fee t.d t.b h)+5
def cost (t : Table) (h : Nat) := (beforeCost t h+RollLayoutCode.fee t.b t.d h)+5

structure Saved (t : Table) (x y : Tape F) : Prop where
  alloc : x.ix 2≤y.ix 2
  high : ∀ i, fence t≤i → y.ix i=x.ix i
  mem : ∀ i, RollRoute.reserve t≤i → i<x.ix 2 → y.mem i=x.mem i

structure Stage (t : Table) (h : Nat) (p : Data F) (x : Tape F) : Prop where
  vector : RollSwap.Vector x ((t.b*t.d)^h)
  raw : Matrix x t.b t.d h (x.ix 0) (fun z => p (true,z))
  low : RollRoute.reserve t ≤ x.ix 0
  depth : x.ix 10=h
  height : x.ix (bank t)=h
  leftLo : RollRoute.reserve t ≤ x.ix (bank t+3)
  leftDim : x.ix (bank t+4)=x.ix (bank t+3)+(area t)^h
  leftSpace : x.ix (bank t+4)≤x.ix 2
  left : ∀ i, i<(area t)^h → x.mem (x.ix (bank t+3)+i)=RollPad.pack t h p false i

theorem begin (s : Input t h p x) :
    ∃ y, Runs (before t) x y (beforeCost t h) ∧ Saved t x y ∧ Stage t h p y := by
  have safe := (RollRowRoute.safe t).1
  have lo := floor t
  have loR := s.rightLo
  have limR := s.rightDim
  have endR := s.rightSpace
  obtain ⟨w,e,f⟩ := first x safe
  have src : RollSwap.Vector w ((t.d*t.b)^h) := ⟨f.zero,
    by rw [f.lo];exact Nat.le_trans lo s.leftLo,by rw [f.lo,f.hi];exact s.leftDim,
    by rw [f.hi,f.free];exact s.leftSpace⟩
  obtain ⟨z,g,r,u,l⟩ := convert (rowPos t false) (colPos t false) (f.height.trans s.depth)
    src (s.left.transport f.lo (fun _ low _ => f.mem _ (Nat.le_trans lo (Nat.le_trans s.leftLo low))))
  obtain ⟨y,k,b⟩ := second z safe
  have start : y.ix 0=x.ix 4 := b.lo.trans ((r.high _ (by omega)).trans f.right)
  have stop : y.ix 1=x.ix 5 := b.hi.trans ((r.high _ (by omega)).trans f.endPtr)
  have keep : Saved t x y := by
    refine ⟨by rw [b.free,←f.free];exact r.alloc,?_,?_⟩
    · intro i hi
      unfold fence at hi
      exact (b.high i hi).trans ((r.high i (by omega)).trans (f.high i hi))
    · intro i lower upper
      rw [b.mem,r.stable i (by omega) (by rw [f.free];exact upper)]
      exact f.mem i (by omega)
  have ht : z.ix (bank t)=h := (r.high _ safe).trans (f.saved.trans s.depth)
  refine ⟨y,(e.seq g).seq k,keep,
    ⟨by rw [b.mem];exact u.zero,by rw [start];omega,?_,?_⟩,?_,by rw [start];exact loR,
    b.height.trans ht,b.saved.trans ht,?_,?_,?_,?_⟩
  · rw [start,stop,Nat.mul_comm t.b]
    exact s.rightDim
  · rw [stop];exact Nat.le_trans endR keep.alloc
  · apply s.right.transport start
    intro i lower upper
    rw [Nat.mul_comm t.b] at upper
    unfold area at limR
    exact keep.mem i (by omega) (by omega)
  · rw [b.left]
    exact Nat.le_trans s.leftLo (Nat.le_trans (Nat.le_of_eq f.lo.symm) r.monotone)
  · rw [b.left,b.endPtr]
    exact u.dim
  · rw [b.endPtr,b.free];exact u.space
  · intro i hi
    rw [b.left,b.mem]
    exact l i hi

theorem execute (s : Input t h p x) :
    ∃ y, Runs (cmd t) x y (cost t h) ∧ Saved t x y ∧ y.ix (bank t)=h ∧
      RollRoute.Input t h (RollPad.pack t h p) y := by
  obtain ⟨w,e,f,z⟩ := begin s
  obtain ⟨u,g,r,v,l⟩ := convert (rowPos t true) (colPos t true) z.depth z.vector z.raw
  have hi := (safe t).1
  have bl : 7≤RollRoute.base t := by have := (RollRoute.index t).1;omega
  obtain ⟨y,k,tg⟩ := third u bl (safe t).2
  have val := (r.high (bank t) hi).trans z.height
  have start := tg.lo.trans (r.high (bank t+3) (by omega))
  have stop := tg.hi.trans (r.high (bank t+4) (by omega))
  have cap : Saved t x y := by
    refine ⟨by rw [tg.free];exact Nat.le_trans f.alloc r.alloc,?_,?_⟩
    · intro i upper
      unfold fence at upper
      exact (tg.high i upper).trans ((r.high i (by omega)).trans (f.high i upper))
    · intro i low lt
      rw [tg.mem,r.stable i (Nat.le_trans (floor t) low) (Nat.lt_of_lt_of_le lt f.alloc)]
      exact f.mem i low lt
  refine ⟨y,(e.seq g).seq k,cap,tg.saved.trans val,tg.height.trans val,
    by rw [start];exact z.leftLo,by rw [stop,start];exact z.leftDim,
    by rw [stop,tg.free];exact Nat.le_trans z.leftSpace r.alloc,
    by rw [tg.right];exact Nat.le_trans z.low r.monotone,?_,
    by rw [tg.endPtr,tg.free];exact v.space,?_,?_⟩
  · rw [tg.endPtr,tg.right,v.dim,side t true]
  · intro i lt
    have lo := z.leftLo
    have dim := z.leftDim
    have free := z.leftSpace
    have := floor t
    rw [start,tg.mem,r.stable _ (by omega) (by omega)]
    exact z.left i lt
  · intro i lt
    rw [tg.right,tg.mem]
    exact l i (by rw [show rows t true * cols t true = area t from side t true]; exact lt)

#print axioms convert
#print axioms begin
#print axioms execute
end RollRowInputs
