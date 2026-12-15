import RollRowMatrix
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Field-independent, dimension-independent rectangular instruction
segment on conventional row-major padded matrices. Origins, depth
and end pointers are runtime index registers; the padding loader itself
is a separate interface. The output stride is the padded leading dimension.
-/
namespace RollRowKernel
open Lean.Grind RollCode RollBlocks RollKernel TensorBlocks TensorAVZ
  ParityCode

variable {sh : Shape} {q e D n m u l N : Nat} {F P : Type} [Field F] [DecidableEq F]
  (a : Recipe sh q e)

def fee (N : Nat) := RollRowMatrix.fee a.tab (height a N)
def coeff (D : Nat) := RollRowMatrix.factor a.tab * (D*a.tab.d)^3

theorem rate (hd : 0<D) (hn : 0<n) : fee a (D*n)^q ≤ coeff a D^q*n^e :=
  TensorLoopPrice.scale (B:=RollRowMatrix.factor a.tab) a.positive a.upper hn hd a.rank
    (Nat.le_refl _)

theorem run (hn : 0<N) (hm : m≤N) (hu : u≤middle sh N) (hl : l≤N)
    {x : Tape F} {v : Data F}
    (s : RollRowInputs.Input a.tab (height a N) (TensorKernel.padded v m u l) x) :
    ∃ y, Runs (RollRowMatrix.cmd a.tab) x y (RollRowMatrix.fee a.tab (height a N)) ∧
      RollRowMatrix.Output a.tab (height a N) (TensorKernel.padded v m u l) x y ∧
      ∀ i, i<m → ∀ j, j<l → y.mem (y.ix 0+i*a.tab.d^(height a N)+j)=product u v (i,j) := by
  obtain ⟨y,g,r⟩ := RollRowMatrix.execute (RollKernel.valid a) s
  obtain ⟨wide,thin⟩ := dimensions a hn
  refine ⟨y,g,r,?_⟩
  intro i hi j hj
  exact (r.read i (Nat.lt_of_lt_of_le hi (Nat.le_trans hm wide))
    j (Nat.lt_of_lt_of_le hj (Nat.le_trans hl wide))).trans
    (TensorKernel.pad_eq v (Nat.le_trans hu thin) (grid_mem.mpr ⟨hi,hj⟩))

variable [IntModule P] [LE P] [DecidableLE P]

theorem segment (hn : 0<N) (hm : m≤N) (hu : u≤middle sh N) (hl : l≤N)
    (sc : Scalars P) (input : Input F P) (ctrl : Ctrl F P) (front back : Program)
    {x : Tape F} {v : Data F}
    (s : RollRowInputs.Input a.tab (height a N) (TensorKernel.padded v m u l) x) :
    ∃ y j, ParityRectRun.Segment
      (code (front ++ RollRowMatrix.program a.tab front.length ++ back) sc input)
      (pack ctrl x front.length) (pack ctrl y (front.length+size (RollRowMatrix.cmd a.tab))) j ∧
      j ≤ fee a N ∧
      RollRowMatrix.Output a.tab (height a N) (TensorKernel.padded v m u l) x y ∧
      ∀ i, i<m → ∀ j, j<l → y.mem (y.ix 0+i*a.tab.d^(height a N)+j)=product u v (i,j) := by
  obtain ⟨y,e,r,o⟩ := run a hn hm hu hl s
  obtain ⟨j,seg,le⟩ := RollCode.bounded sc input e ctrl front back
  exact ⟨y,j,seg,le,r,o⟩

theorem rect64 {k : Nat} (b : Recipe .rect (2*k) (4*k+1)) (hn : 0<n)
    (sc : Scalars P) (input : Input F P) (ctrl : Ctrl F P) (front back : Program)
    {x : Tape F} {v : Data F}
    (s : RollRowInputs.Input b.tab (height b (64*n))
      (TensorKernel.padded v (64*n) (FiveBound.width n) (64*n)) x) :
    ∃ y j, ParityRectRun.Segment
      (code (front ++ RollRowMatrix.program b.tab front.length ++ back) sc input)
      (pack ctrl x front.length) (pack ctrl y (front.length+size (RollRowMatrix.cmd b.tab))) j ∧
      j ≤ fee b (64*n) ∧ j^(2*k) ≤ (coeff b 64)^(2*k)*n^(4*k+1) ∧
      RollRowMatrix.Output b.tab (height b (64*n))
        (TensorKernel.padded v (64*n) (FiveBound.width n) (64*n)) x y ∧
      ∀ i, i<64*n → ∀ j, j<64*n →
        y.mem (y.ix 0+i*b.tab.d^(height b (64*n))+j)=product (FiveBound.width n) v (i,j) := by
  have padded : FiveBound.width n ≤ middle .rect (64*n) :=
    FiveBound.width_iff.mpr (Nat.le_trans (by omega) (FiveBound.width_cover (64*n)))
  obtain ⟨y,j,p,le,r⟩ := segment b (by omega) (Nat.le_refl _) padded (Nat.le_refl _)
    sc input ctrl front back s
  exact ⟨y,j,p,le,Nat.le_trans (Nat.pow_le_pow_left le _) (rate b (by decide : 0<64) hn),r⟩

#print axioms rate
#print axioms run
#print axioms segment
#print axioms rect64
end RollRowKernel
