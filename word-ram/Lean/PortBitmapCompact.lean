import BitmapLocate
import BitmapOrder
import StencilPivotWindow
import PortPeelLead
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Destructive conversion of the resident side bitmaps to the exact
active-label ABI. It does not assume the order, the number of selected
labels on either side, or the payload pointers in low registers. -/
namespace PortBitmapCompact
open Lean.Grind StencilCode StencilPort PortBitmap StencilPivotCursor
  StencilPivotWindow
open RollCode (Tape)
open StencilRelink (Buffer)
open TensorBlocks (Table)
open FiveStore (Store)

def cmd (t : Table) := BitmapLocate.seek t ;;ₜ BitmapPack.cmd
def fee (N : Nat) := 39*N+23

variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F}
  {t : Table} {s : Store F} {N D w p r : Nat} {R C : List Nat}

structure Output (t : Table) (s : Store F) (N w D p : Nat) (R C : List Nat)
    (x y : Tape F) : Prop where
  buffer : Buffer t s N w D y
  input : PortPeelABI.Input t N D p (order N R) (order N C) y
  guard : PortPeelABI.Guard t N D p x y
  fixed : ∀ k, (k<10 ∨ 27≤k) → (k<p ∨ p+2*N≤k) → y.ix k=x.ix k
  mem : y.mem=x.mem

theorem run (b : Buffer t s N w D x) (count : x.ix (key D N+3)=r)
    (le : r≤N) (ptr : p=key D N+8+r) (room : p+2*N≤x.ix (header t+1))
    (marked : Marked N p R C x) :
    ∃ y, Runs (cmd t) x y (fee N) ∧ Output t s N w D p R C x y := by
  have := ceiling t
  have := bounds b
  obtain ⟨z,g,h⟩ := BitmapLocate.run b count
  have m : Marked N p R C z := by
    exact ⟨fun i hi => by rw [h.keep _ (by omega)];exact marked.rows i hi,
      fun i hi => by rw [h.keep _ (by omega)];exact marked.cols i hi⟩
  have dim : z.ix 1=N := (h.keep _ (by omega)).trans b.live.factors.dim
  obtain ⟨y,k,o⟩ := BitmapPack.run (by omega : 27≤p) (h.cursor.trans ptr.symm) dim m
  have f (i : Nat) (l : i<10 ∨ 27≤i) (q : i<p ∨ p+2*N≤i) : y.ix i=x.ix i :=
    (o.fixed i l q).trans (h.keep _ (by omega))
  have mem := o.mem.trans h.mem
  have high : y.ix (header t+1)=x.ix (header t+1) := f _ (by omega) (by omega)
  have buffer : Buffer t s N w D y :=
    keep b (fun _ _ => f _ (by omega) (by omega)) (fun i _ => congrFun mem i)
  refine ⟨y,(g.seq k).mono ?_,buffer,
    ⟨by omega,by omega,o.first,o.middle,o.last,o.rows,o.cols⟩,
    ⟨by omega,fun _ _ _ hp => f _ (by omega) hp,fun i _ _ => congrFun mem i⟩,f,mem⟩
  unfold BitmapLocate.fee BitmapPack.fee fee;omega

#print axioms run
end PortBitmapCompact
