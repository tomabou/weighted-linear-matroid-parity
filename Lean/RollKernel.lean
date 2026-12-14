import RollMatrix
import RollLayout
import TensorLoopPrice
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Compile *one fixed program*, valid for all dimensions and fields, from
the integral rank input. This file gives the ABI with explicit pointers
and depth. The two input streams have a concrete, reversible packing,
including the zero-padded bands. No arithmetic, transpose, or coefficient
oracle is added to ParityCode. Preparing unpadded caller data is separate.
-/
namespace RollKernel
open Lean.Grind RollCode RollBlocks RollTensor TensorBlocks ParityCode
  TensorAVZ FiveBoundTensor
attribute [local instance] Semiring.natCast Ring.intCast

structure Recipe (sh : Shape) (q e : Nat) where
  tab : Table
  shape : tab.d = side sh tab.b
  unit : tab.L = 1
  cert : TensorCertificate.Certificate tab 0
  rank : (2*max tab.r (tab.d*tab.d))^q ≤ tab.d^e
  positive : 0 < q
  upper : e ≤ 3*q

variable {sh : Shape} {q e D n m u l : Nat} {F P : Type} [Field F] [DecidableEq F]

theorem select (h : TensorSeedCast.Exact sh q e) (hq : 0 < q)
    (room : 2*q+1 ≤ e) (upper : e ≤ 3*q) : Nonempty (Recipe sh q e) := by
  obtain ⟨t,shape,unit,cert,rank⟩ := TensorLoopPrice.pick h hq room
  exact ⟨⟨t,shape,unit,cert,rank,hq,upper⟩⟩

variable (a : Recipe sh q e)

omit [DecidableEq F] in
theorem valid : Valid a.tab F := by
  apply TensorCertificate.valid a.cert
  · exact Semiring.natCast_zero
  · rw [a.unit,Semiring.natCast_one]
    exact Ne.symm Field.zero_ne_one

def height (N : Nat) := depth a.tab.d N
def amount (N : Nat) := RollMatrix.price a.tab (height a N)
def constant (D : Nat) := RollMatrix.factor a.tab * (D*a.tab.d)^3

theorem rate (hd : 0 < D) (hn : 0 < n) :
    amount a (D*n) ^ q ≤ constant a D ^ q * n^e :=
  TensorLoopPrice.scale (B:=RollMatrix.factor a.tab) a.positive a.upper hn hd a.rank
    (Nat.le_refl _)

variable {N : Nat} [IntModule P] [LE P] [DecidableLE P]

def buffered (N m u l : Nat) (v : Data F) :=
  RollPad.stream a.tab (height a N) m u l v

theorem dimensions (hn : 0<N) :
    N ≤ a.tab.d^(height a N) ∧ middle sh N ≤ a.tab.b^(height a N) :=
  ⟨(padding a.tab.wide hn).1,fits a.shape N hn⟩

theorem output (hn : 0<N) (hm : m≤N) (hu : u≤middle sh N) (hl : l≤N)
    (v : Data F) {x y : Tape F}
    (r : RollMatrix.Output a.tab (height a N) (buffered a N m u l v) x y)
    {z : Cell} (hz : z ∈ grid m l) :
    y.mem (y.ix 0+atOutput a.tab (height a N) z) = product u v z := by
  obtain ⟨wide,thin⟩ := dimensions a hn
  exact (r.result _ (outputBound _ _ _)).trans
    (RollPad.multiply a.tab (valid a) (Nat.le_trans hm wide) (Nat.le_trans hu thin)
      (Nat.le_trans hl wide) v hz)

theorem segment (hn : 0<N) (hm : m≤N) (hu : u≤middle sh N) (hl : l≤N)
    (sc : Scalars P) (input : Input F P) (ctrl : Ctrl F P)
    (front back : Program) {x : Tape F} (v : Data F)
    (ready : RollRoute.Input a.tab (height a N) (buffered a N m u l v) x) :
    ∃ y j, ParityRectRun.Segment
      (code (front ++ RollMatrix.program a.tab front.length ++ back) sc input)
      (pack ctrl x front.length)
      (pack ctrl y (front.length + size (RollMatrix.engine a.tab))) j ∧
      j ≤ amount a N ∧
      RollMatrix.Output a.tab (height a N) (buffered a N m u l v) x y ∧
      ∀ z ∈ grid m l, y.mem (y.ix 0+atOutput a.tab (height a N) z) = product u v z := by
  obtain ⟨y,j,run,lim,r⟩ := RollMatrix.machine (valid a) ready sc input ctrl front back
  exact ⟨y,j,run,lim,r,fun _ hz => output a hn hm hu hl v r hz⟩

def arguments (N m u l : Nat) (v : Data F) (x : Tape F) (start : Nat) :=
  RollLayout.encode a.tab (height a N) (buffered a N m u l v) x start

theorem contiguous (hn : 0<N) (hm : m≤N) (hu : u≤middle sh N) (hl : l≤N)
    (sc : Scalars P) (input : Input F P) (ctrl : Ctrl F P)
    (front back : Program) (v : Data F) (x : Tape F) {start : Nat}
    (lo : RollRoute.reserve a.tab ≤ start) :
    ∃ y j, ParityRectRun.Segment
      (code (front ++ RollMatrix.program a.tab front.length ++ back) sc input)
      (pack ctrl (arguments a N m u l v x start) front.length)
      (pack ctrl y (front.length + size (RollMatrix.engine a.tab))) j ∧
      j ≤ amount a N ∧
      (∀ i, RollRoute.base a.tab+4 ≤ i → y.ix i = x.ix i) ∧
      (∀ i, RollRoute.reserve a.tab ≤ i → i < start → y.mem i = x.mem i) ∧
      (∀ z ∈ grid m l, y.mem (y.ix 0+atOutput a.tab (height a N) z) = product u v z) := by
  let w := buffered a N m u l v
  have s := RollLayout.ready a.tab (height a N) w x lo
  obtain ⟨y,j,run,lim,r,out⟩ := segment a hn hm hu hl sc input ctrl front back v s
  obtain ⟨keep,high⟩ := RollLayout.outside a.tab (height a N) w x start
  refine ⟨y,j,run,lim,fun i hi => (r.preserve.high i hi).trans (high i (by omega)),?_,out⟩
  intro i low lt
  have bound : i < (RollLayout.encode a.tab (height a N) w x start).ix 2 := by
    change i < start+(area a.tab)^(height a N)+(area a.tab)^(height a N)
    omega
  exact (r.preserve.stable i low bound).trans (keep i (Or.inl lt))

#print axioms select
#print axioms valid
#print axioms rate
#print axioms output
#print axioms segment
#print axioms contiguous
end RollKernel
