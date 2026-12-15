import StencilInit
import StencilRelink
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Closed Buffer / Frame interfaces for startup, arbitrary single-cell
reads and manual reset. The latter refreshes the aligned links as well
as the mutable matrix headers before returning control.
-/
namespace StencilBufferIO
open Lean.Grind StencilCode StencilRelink StencilPort StencilRankLayout StencilIndexState
open RollCode (Tape)
open FiveStore (Store Mat initial reset)
open TensorBlocks (Table)
open RollKernel (Recipe)
variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F}
  {n N w D A q e : Nat} {t : Table} {M : Mat F} {s : Store F} {sh : TensorAVZ.Shape}

theorem floor (t : Table) : 3≤RollRoute.reserve t := by
  have area : 2≤RollBlocks.area t :=
    Nat.le_trans t.wide (Nat.le_mul_of_pos_right t.d t.thin)
  have h := RollRoute.scratch t false
  unfold RollScalar.limit at h
  omega

omit [DecidableEq F] in
theorem fromChart (o : StencilInit.Output t n A M x y) :
    Buffer t (initial M) (64*n) (FiveBound.width n) (StencilStartup.directory t n) y :=
  ⟨o.live,o.indexed,o.ptr,o.live.positive⟩

theorem start (c : StencilStartup.Chart t n A M x) :
    ∃ y, Runs (StencilStartup.cmd t) x y (StencilStartup.fee n) ∧
      Buffer t (initial M) (64*n) (FiveBound.width n) (StencilStartup.directory t n) y ∧
      StencilInit.Output t n A M x y := by
  obtain ⟨y,g,h⟩ := StencilInit.run c
  exact ⟨y,g,fromChart h,h⟩

theorem run (p : Buffer t s N w D x) (room : N≤64*w*w)
    (hi : x.ix 20<N) (hj : x.ix 21<N) :
    ∃ y, Runs (StencilRawRead.cmd t) x y (StencilRawRead.cost t w) ∧
      y.mem 1=FiveStore.eval s (x.ix 20) (x.ix 21) ∧ Buffer t s N w D y ∧ Frame t N D x y := by
  obtain ⟨y,g,r,l,d⟩ := StencilRawRead.run p.directory p.live room hi hj
  have := (headroom t).1
  have := p.live.rptr
  have := p.ptr
  have := floor t
  refine ⟨y,g,r.read,⟨l,d,by rw [r.fixed _ (by omega)];exact p.ptr,p.small⟩,
    Nat.le_of_eq (r.fixed _ (by omega)).symm,fun _ lo _ => r.stable _ (by omega),
    ⟨r.fixed _ (by omega),r.fixed _ (by omega)⟩,fun _ h _ => r.fixed _ (by omega),
    Nat.le_of_eq (r.fixed _ (by omega)).symm⟩

def flush (a : Recipe sh q e) := StencilTick.flush a ;;ₜ StencilInstall.cmd a.tab
def fee (a : Recipe sh q e) (N : Nat) := StencilRepeat.fee a N+1+256*N^2

theorem explicit (a : Recipe sh q e) (hu : w≤TensorAVZ.middle sh N)
    (p : Buffer a.tab s N w D x) :
    ∃ y, Runs (flush a) x y (fee a N) ∧
      Buffer a.tab (reset s) N w D y ∧ Frame a.tab N D x y := by
  obtain ⟨z,g,l,r,f⟩ := StencilTickRead.explicit a hu p.live
  have ptr : D=z.ix (header a.tab+5)+N := by rw [r.owners.2];exact p.ptr
  have space : StencilInstall.Space a.tab N w D z :=
    ⟨manual p.directory.eligible r f,by rw [r.owners.1];exact p.directory.labels.1,ptr⟩
  obtain ⟨y,e,k,h⟩ := StencilInstall.run l space
  have frame := installed h
  exact ⟨y,g.seq e,⟨k,h.indexed,by rw [frame.owners.2];exact ptr,k.positive⟩,
    (old r p.ptr).trans frame⟩

#print axioms floor
#print axioms start
#print axioms run
#print axioms explicit
end StencilBufferIO
