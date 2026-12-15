import PortSeedUnpack
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Cards before locating the old matching's crossing. The donor cells
and the scratch word are not premises. Written cards precede the
immutable pool of masks, as does the rewind sentinel. -/
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}

namespace Seed
open StencilPivotQueue (Pairs words)
variable {xs : Pairs} {P₀ b d r : Nat}


structure Bare (N M A E : Nat) (x : Ctrl F P) (p : Gate Nat) (J : Nat) : Prop where
  low : M+N≤J
  room : J+7≤E
  high : E<A
  tip : x.index J=PortTwin.tip p
  bud : x.index (J+1)=PortTwin.bud p
  mode : x.index (J+2)=(!p.tipRow).toNat
  first : E<x.index (J+3)
  last : x.index (J+3)+N≤A
  source : ∀i<N,x.index (x.index (J+3)+i)=(inside p i).toNat
  toRow : p.col<N
  toCol : p.row<N

def blanks (N M A E : Nat) (x : Ctrl F P) : Nat→List (Gate Nat)→Prop
  | _,[] => True
  | J,p::ps => Bare N M A E x p J ∧ blanks N M A E x (J+7) ps

structure Frame (N M J E : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀ k,(k<11 ∨ 45≤k ∧ k≠47) → k<M ∨ M+N≤k → k<J ∨ E≤k → y.index k=x.index k
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Frame.refl (x : Ctrl F P) : Frame N M J J x x :=
  ⟨fun _ _ _ _=>rfl,rfl,rfl,rfl⟩

theorem Frame.trans (h : Frame N M J b x y) (e : Frame N M b E y z) :
    J≤b → b≤E → Frame N M J E x z := by
  intro lo hi
  refine ⟨?_,e.field.trans h.field,e.val.trans h.val,e.res.trans h.res⟩
  intro k a c g
  exact (e.keep _ a c (by omega)).trans (h.keep _ a c (by omega))

theorem Bare.keep (c : Bare N M A E x p J)
    (f : ∀k,J≤k → k<J+4 ∨ E≤k → y.index k=x.index k) : Bare N M A E y p J := by
  have l := c.room
  have b := c.first
  refine ⟨c.low,l,c.high,(f _ (by omega) (by omega)).trans c.tip,
    (f _ (by omega) (by omega)).trans c.bud,(f _ (by omega) (by omega)).trans c.mode,
    ?_,?_,?_,c.toRow,c.toCol⟩
  · rw [f _ (by omega) (by omega)];exact b
  · rw [f _ (by omega) (by omega)];exact c.last
  intro i h
  rw [f (J+3) (by omega) (by omega),f _ (by omega) (by omega),c.source _ h]

theorem blanks.keep (c : blanks N M A E x J ps) (f : ∀k,J≤k → y.index k=x.index k) :
    blanks N M A E y J ps := by
  induction ps generalizing J with
  | nil => trivial
  | cons p ps ih => exact ⟨c.1.keep (fun k a _=>f k a),ih c.2 (fun k a=>f k (by omega))⟩

theorem Bare.fill (c : Bare N M A E x p J) (sel : Selected p (a.src p.row) (m (a.src p.row)) xs)
    (bounded : ∀e∈xs,e.1<N ∧ e.2<N) (i : x.index (J+4)=a.src p.row)
    (j : x.index (J+5)=m (a.src p.row)) (r : x.index (J+6)=M) : Card N M A x a m p J := by
  have b := c.first
  have l := c.low
  have room := c.room
  have hi := c.high
  have small := bounded _ sel.mem
  exact ⟨l,by omega,c.tip,c.bud,c.mode,by omega,c.last,c.source,i,j,r,
    small.1,small.2,c.toRow,c.toCol⟩

structure State (N M P₀ J E : Nat) (x : Ctrl F P) (xs : Pairs) : Prop where
  floor : 49≤P₀
  rest : P₀+2*xs.length≤M
  high : M+N≤J
  first : x.index 45=P₀
  last : x.index 46=P₀+2*xs.length
  scratch : x.index 27=M
  cursor : x.index 47=J
  stop : x.index 48=E
  dim : x.index 1=N
  data : arcs x M P₀ xs
  bounded : ∀e∈xs,e.1<N ∧ e.2<N

theorem State.move (h : State N M P₀ J E x xs) (f : Frame N M J b x y) (le : J≤b)
    (c : y.index 47=b) (s : y.index 27=M) : State N M P₀ b E y xs := by
  have lo := h.floor
  have hi := h.rest
  have d := h.high
  exact ⟨lo,hi,by omega,(f.keep _ (by decide) (by omega) (by omega)).trans h.first,
    (f.keep _ (by decide) (by omega) (by omega)).trans h.last,s,c,
    (f.keep _ (by decide) (by omega) (by omega)).trans h.stop,
    (f.keep _ (by decide) (by omega) (by omega)).trans h.dim,
    h.data.keep (fun k l e=>f.keep k (by omega) (by omega) (by omega)),h.bounded⟩

#print axioms State.move
#print axioms Bare.fill
end Seed
end PortTwin
