import RollRowSetup
import RollRowKernel
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Single fixed CPU program, all field characteristics and scales,
ordinary compact row-major inputs and row-major output with the actual
stride returned in register 3. Every resize, layout change, pointer
setup and final store is charged. No precomputed digit maps, padding
cells, strides, recursion depths or temporary zeroes are required. -/
namespace RollRowFull
open Lean.Grind RollCode ParityMachine RollBlocks RollKernel TensorBlocks TensorAVZ
  ParityCode RollRowRoute

variable {sh : Shape} {q e D n m u l N : Nat} {F P : Type} [Field F] [DecidableEq F]
  (a : Recipe sh q e)

def cmd := ((RollRowSetup.cmd a.tab ;;ₛ .atom (.mov (fence a.tab) 9)) ;;ₛ
    RollRowMatrix.cmd a.tab) ;;ₛ .atom (.mov 3 (fence a.tab))

def program (origin : Nat) := RollCode.emit (cmd a) origin

def factor := RollRowSetup.factor a.tab + RollRowMatrix.factor a.tab + 2
def fee (N : Nat) := TensorLoopPrice.period a.tab (factor a) N
def coeff (D : Nat) := factor a * (D*a.tab.d)^3

theorem rate (hd : 0<D) (hn : 0<n) : fee a (D*n)^q ≤ coeff a D^q*n^e :=
  TensorLoopPrice.scale a.positive a.upper hn hd a.rank (Nat.le_refl _)

theorem positive (N : Nat) : 0 < fee a N := by
  have b : 0 < max a.tab.r (square a.tab) := Nat.lt_of_lt_of_le (squarePos _) (Nat.le_max_right _ _)
  exact Nat.mul_pos (Nat.mul_pos (by unfold factor;omega) (Nat.succ_pos _))
    (Nat.pow_pos b)

theorem estimate (N : Nat) :
    ((RollRowSetup.fee a.tab (height a N)+1)+RollRowMatrix.fee a.tab (height a N))+1
      ≤ fee a N := by
  let h := height a N
  let M := max a.tab.r (square a.tab)
  have bound : area a.tab ≤ M :=
    Nat.le_trans (Nat.mul_le_mul_left _ a.tab.le) (Nat.le_max_right _ _)
  have cap := Nat.mul_le_mul_left (RollRowSetup.factor a.tab*(h+1)) (Nat.pow_le_pow_left bound h)
  have pos : 0 < (h+1)*M^h :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.lt_of_lt_of_le (areaPos a.tab) bound))
  change ((RollRowSetup.factor a.tab*(h+1)*(area a.tab)^h+1)+
    RollRowMatrix.factor a.tab*(h+1)*M^h)+1 ≤ factor a*(h+1)*M^h
  unfold factor
  rw [Nat.add_mul _ 2,Nat.add_mul _ (RollRowMatrix.factor a.tab),Nat.add_mul _ (2*_),
    Nat.add_mul _ (RollRowMatrix.factor a.tab*_),Nat.mul_assoc 2]
  omega

structure Output (N m u l : Nat) (v : Data F) (x y : Tape F) : Prop where
  start : x.ix 2 ≤ y.ix 0
  dim : y.ix 1=y.ix 0+(square a.tab)^height a N
  space : y.ix 1≤y.ix 2
  stride : y.ix 3=a.tab.d^height a N
  high : ∀ i, fence a.tab+1≤i → y.ix i=x.ix i
  stable : ∀ i, RollRoute.reserve a.tab≤i → i<x.ix 2 → y.mem i=x.mem i
  read : ∀ i, i<m → ∀ j, j<l → y.mem (y.ix 0+i*y.ix 3+j)=product u v (i,j)

def spill (t : Table) (x : Tape F) := act x (.mov (fence t) 9)

theorem safeFence (t : Table) : 18≤fence t := by
  have := (safe t).1
  unfold fence
  omega

omit [DecidableEq F] in
theorem spilled {x : Tape F} {t : Table} {h : Nat} {p : Data F}
    (s : RollRowInputs.Input t h p x) : RollRowInputs.Input t h p (spill t x) := by
  have low (i : Nat) (hi : i≤5) : (spill t x).ix i=x.ix i := by
    have := safeFence t
    simp [spill,act,setI,put,show i≠fence t by omega]
  refine ⟨(low _ (by decide)).trans s.depth,by rw [low _ (by decide)];exact s.leftLo,
    ?_,?_,by rw [low _ (by decide)];exact s.rightLo,?_,?_,?_,?_⟩
  · rw [low _ (by decide),low _ (by decide),s.leftDim]
  · rw [low _ (by decide),low _ (by decide)];exact s.leftSpace
  · rw [low _ (by decide),low _ (by decide),s.rightDim]
  · rw [low _ (by decide),low _ (by decide)];exact s.rightSpace
  · exact s.left.transport (low _ (by decide)) (fun _ _ _ => rfl)
  · exact s.right.transport (low _ (by decide)) (fun _ _ _ => rfl)

theorem run (hn : 0<N) (hm : m≤N) (hu : u≤middle sh N) (hl : l≤N)
    {x : Tape F} {v : Data F} (s : RollRowSetup.Entry a.tab N m u l v x) :
    ∃ y, Runs (cmd a) x y (fee a N) ∧ Output a N m u l v x y := by
  obtain ⟨wide,thin⟩ := dimensions a hn
  obtain ⟨w,init,p⟩ := RollRowSetup.execute s (h:=height a N) rfl
    (Nat.le_trans hm wide) (Nat.le_trans hu thin) (Nat.le_trans hl wide)
  let z := spill a.tab w
  obtain ⟨r,core,b,o⟩ := RollRowKernel.run a hn hm hu hl (spilled p.input)
  have room := safeFence a.tab
  have save : Runs (.atom (.mov (fence a.tab) 9)) w z 1 := Runs.atom _ _
  have alloc : z.ix 2=w.ix 2 := by
    simp [z,spill,act,setI,put,show 2≠fence a.tab by omega]
  have stride : r.ix (fence a.tab)=a.tab.d^height a N := by
    rw [b.high _ (Nat.le_refl _)]
    simp [spill,act,setI,put,p.stride]
  let y := act r (.mov 3 (fence a.tab))
  have ret : Runs (.atom (.mov 3 (fence a.tab))) r y 1 := Runs.atom _ _
  have result : y.ix 3=a.tab.d^height a N := by simp [y,act,setI,put,stride]
  refine ⟨y,(((init.seq save).seq core).seq ret).mono (estimate a N),
    Nat.le_trans p.alloc (Nat.le_trans (Nat.le_of_eq alloc.symm) b.start),
    b.dim,b.space,result,?_,?_,?_⟩
  · intro i hi
    have same : y.ix i=r.ix i := by simp [y,act,setI,put,show i≠3 by omega]
    rw [same,b.high i (by omega)]
    simp [spill,act,setI,put,show i≠fence a.tab by omega,p.high i (by omega)]
  · intro i low lt
    have limit : i<z.ix 2 := by rw [alloc];exact Nat.lt_of_lt_of_le lt p.alloc
    exact (b.stable i low limit).trans (p.stable i (Nat.le_trans (floor a.tab) low) lt)
  · intro i hi j hj
    rw [result]
    exact o i hi j hj

variable [IntModule P] [LE P] [DecidableLE P]

theorem segment (hn : 0<N) (hm : m≤N) (hu : u≤middle sh N) (hl : l≤N)
    (sc : Scalars P) (input : Input F P) (ctrl : Ctrl F P) (front back : Program)
    {x : Tape F} {v : Data F} (s : RollRowSetup.Entry a.tab N m u l v x) :
    ∃ y j, ParityRectRun.Segment
      (code (front ++ program a front.length ++ back) sc input)
      (pack ctrl x front.length) (pack ctrl y (front.length+size (cmd a))) j ∧
      j ≤ fee a N ∧ Output a N m u l v x y := by
  obtain ⟨y,e,r⟩ := run a hn hm hu hl s
  obtain ⟨j,seg,le⟩ := RollCode.bounded sc input e ctrl front back
  exact ⟨y,j,seg,le,r⟩

theorem rect64 {k : Nat} (b : Recipe .rect (2*k) (4*k+1)) (hn : 0<n)
    (sc : Scalars P) (input : Input F P) (ctrl : Ctrl F P) (front back : Program)
    {x : Tape F} {v : Data F}
    (s : RollRowSetup.Entry b.tab (64*n) (64*n) (FiveBound.width n) (64*n) v x) :
    ∃ y j, ParityRectRun.Segment
      (code (front ++ program b front.length ++ back) sc input)
      (pack ctrl x front.length) (pack ctrl y (front.length+size (cmd b))) j ∧
      j ≤ fee b (64*n) ∧ j^(2*k) ≤ (coeff b 64)^(2*k)*n^(4*k+1) ∧
      Output b (64*n) (64*n) (FiveBound.width n) (64*n) v x y := by
  have padded : FiveBound.width n ≤ middle .rect (64*n) :=
    FiveBound.width_iff.mpr (Nat.le_trans (by omega) (FiveBound.width_cover (64*n)))
  obtain ⟨y,j,p,le,r⟩ := segment b (by omega) (Nat.le_refl _) padded (Nat.le_refl _)
    sc input ctrl front back s
  exact ⟨y,j,p,le,Nat.le_trans (Nat.pow_le_pow_left le _) (rate b (by decide : 0<64) hn),r⟩

#print axioms rate
#print axioms positive
#print axioms estimate
#print axioms spilled
#print axioms run
#print axioms segment
#print axioms rect64
end RollRowFull
