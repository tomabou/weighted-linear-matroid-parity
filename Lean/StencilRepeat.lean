import StencilRefresh

/-!
Single, reusable reset instruction list. Input and output satisfy the
same physical representation relation, with FiveStore.reset applied
exactly once. There is no separate code, shape, or layout oracle. This
result includes the work to restore owner pointers, clear all factor
capacity and republish the headers. It does not implement the other
FiveStore commands, the parity search, or initial basis construction.
-/
namespace StencilRepeat
open Lean.Grind StencilCode StencilShape
open RollCode (Tape pack)
open RollKernel (Recipe)
open FiveStore (Store)
open ParityCode (Ctrl Program Scalars code)

variable {F P : Type} [Field F] [DecidableEq F] {x : Tape F} {s : Store F}
  {N w n k D q e : Nat} {sh : TensorAVZ.Shape} (a : Recipe sh q e)

def cmd := StencilFull.cmd a ;;ₜ StencilRefresh.cmd a.tab
def program (origin : Nat) := emit (cmd a) origin
def factor := StencilFull.factor a + 130
def fee (N : Nat) := TensorLoopPrice.period a.tab (factor a) N
def coeff (D : Nat) := factor a*(D*a.tab.d)^3

theorem rate (hd : 0<D) (hn : 0<n) : fee a (D*n)^q ≤ coeff a D^q*n^e :=
  TensorLoopPrice.scale a.positive a.upper hn hd a.rank (Nat.le_refl _)

theorem charged (hn : 0<N) (hw : w≤N) :
    StencilFull.fee a N + StencilRefresh.cost N w ≤ fee a N := by
  have lim := Nat.le_trans (StencilRefresh.charged hn hw)
    (Nat.mul_le_mul_left 130 (StencilFull.room a hn))
  unfold StencilFull.fee fee TensorLoopPrice.period factor
  rw [Nat.add_mul _ 130,Nat.add_mul _ (130*_),Nat.mul_assoc 130]
  exact Nat.add_le_add_left lim _

theorem run (hn : 0<N) (hu : w≤TensorAVZ.middle sh N)
    (p : Recyclable a.tab s N w x) :
    ∃ y, Runs (cmd a) x y (fee a N) ∧ StencilRefresh.Result a.tab s N w x y := by
  obtain ⟨z,e,m⟩ := StencilFull.run a hn hu p.toEntry
  obtain ⟨y,f,r⟩ := StencilRefresh.run hn p m
  exact ⟨y,(e.seq f).mono (charged a hn p.narrow),r⟩

variable [IntModule P] [LE P] [DecidableLE P]

theorem segment (hn : 0<N) (hu : w≤TensorAVZ.middle sh N)
    (sc : Scalars P) (u : ParityCode.Input F P) (ctrl : Ctrl F P) (front back : Program)
    (p : Recyclable a.tab s N w x) :
    ∃ y j, ParityRectRun.Segment
      (code (front ++ program a front.length ++ back) sc u)
      (pack ctrl x front.length) (pack ctrl y (front.length+size (cmd a))) j ∧
      j≤fee a N ∧ StencilRefresh.Result a.tab s N w x y := by
  obtain ⟨y,e,r⟩ := run a hn hu p
  obtain ⟨j,g,l⟩ := bounded sc u e ctrl front back
  exact ⟨y,j,g,l,r⟩

theorem rect64 (b : Recipe .rect (2*k) (4*k+1)) (hn : 0<n)
    (sc : Scalars P) (u : ParityCode.Input F P) (ctrl : Ctrl F P) (front back : Program)
    (p : Recyclable b.tab s (64*n) (FiveBound.width n) x) :
    ∃ y j, ParityRectRun.Segment
      (code (front ++ program b front.length ++ back) sc u)
      (pack ctrl x front.length) (pack ctrl y (front.length+size (cmd b))) j ∧
      j≤fee b (64*n) ∧ j^(2*k)≤(coeff b 64)^(2*k)*n^(4*k+1) ∧
      StencilRefresh.Result b.tab s (64*n) (FiveBound.width n) x y := by
  have padded : FiveBound.width n ≤ TensorAVZ.middle .rect (64*n) :=
    FiveBound.width_iff.mpr (Nat.le_trans (by omega) (FiveBound.width_cover (64*n)))
  obtain ⟨y,j,g,l,r⟩ := segment b (by omega) padded sc u ctrl front back p
  exact ⟨y,j,g,l,Nat.le_trans (Nat.pow_le_pow_left l _) (rate b (by decide : 0<64) hn),r⟩

#print axioms rate
#print axioms charged
#print axioms run
#print axioms segment
#print axioms rect64
end StencilRepeat
