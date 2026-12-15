import StencilClipBuild
/-! Two independent shape masks and optional patch at a signed
border coordinate. In particular dead physical slots (and all
never-used slots) can be suppressed in BOTH factor streams. -/
namespace WordField.Gate
open Lean.Grind StencilCode StencilPivotFrame StencilQuiet ParityMachine StencilPort
open StencilRelink (Buffer)
open RollCode (Tape setI)
open TensorBlocks (Table)
open FiveStore (Store eval)
open StencilClipLane (Bits)
open StencilClipPatch (sign slot)
open StencilClipPass (slotFixed)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {s : Store F} {t : Table}
  {x y z : Tape F} {N w D : Nat} {H K : Nat→Bool} {rev border : Bool}

def exchange : List Atom := [.mov 26 27,.mov 27 30,.mov 30 26]

def flip (x : Tape F) := after x exchange

theorem unchanged (x : Tape F) (i : Nat) (a : i≠26) (b : i≠27) (c : i≠30) :
    (flip x).ix i=x.ix i := by simp [flip,exchange,after,act,setI,put,a,b,c]

theorem turn (h : Buffer t s N w D x) : Buffer t s N w D (flip x) := by
  have high : 30<header t:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
  have r:=h.live.rptr
  have l:=h.live.lptr
  have m : Pins t N x (flip x) := fun _ e=>unchanged _ _ (by omega) (by omega) (by omega)
  have p : Frame t N x (flip x) := ⟨m,fun _ _ _ _=>rfl⟩
  refine ⟨p.live h.live rfl rfl h.live.left h.live.right ?_ ?_ ?_ ?_,
    StencilQuiet.indexed m h.live h.directory,
    by rw [unchanged _ _ (by omega) (by omega) (by omega)];exact h.ptr,h.small⟩
  · intro i hi;rw [unchanged _ _ (by omega) (by omega) (by omega)];exact h.live.rows i hi
  · intro i hi;rw [unchanged _ _ (by omega) (by omega) (by omega)];exact h.live.cols i hi
  · exact fun i hi=>(h.live.leftCoeff i hi).2.2
  exact fun i hi=>(h.live.rightCoeff i hi).2.2

theorem turnKept {A B : Nat} (g : Kept x y A B) : Kept (flip x) (flip y) A B := by
  refine ⟨?_,g.old⟩
  intro i m
  by_cases b : i=27
  · subst i;exact g.fixed 30 (by unfold Fixed;decide)
  by_cases c : i=30
  · subst i;exact g.fixed 27 (by unfold Fixed;decide)
  have h : i≠26 := by unfold Fixed at m;omega
  rw [unchanged _ _ h b c,unchanged _ _ h b c,g.fixed _ m]

theorem unturn {A B : Nat} (g : Kept (flip x) y A B) : Kept x (flip y) A B := by
  refine ⟨?_,g.old⟩
  intro i m
  by_cases b : i=27
  · subst i;exact g.fixed 30 (by unfold Fixed;decide)
  by_cases c : i=30
  · subst i;exact g.fixed 27 (by unfold Fixed;decide)
  have h : i≠26 := by unfold Fixed at m;omega
  rw [unchanged _ _ h b c,g.fixed _ m,unchanged _ _ h b c]

def lane (t : Table) (col scale : Bool) (border : Bool) :=
  if border then StencilClipPass.cmd t col scale else StencilClipLane.cmd t col scale

def cell (s : Store F) (H : Nat→Bool) (col scale : Bool) (x : Tape F) (border : Bool) (i : Nat) :=
  if border ∧ i=x.ix (slot col) then sign F scale else StencilClipLane.value s H col scale x i

structure Out (s : Store F) (H : Nat→Bool) (col scale border : Bool) (x y : Tape F) (N : Nat) : Prop
    extends Kept x y (x.ix 25) (x.ix 25+N) where
  d : y.ix 22=x.ix 22
  r : y.ix 23=x.ix 23
  target : y.ix 25=x.ix 25+N
  data : ∀ i, i<N → y.mem (x.ix 25+i)=cell s H col scale x border i

theorem side (col scale border : Bool) (bits : Bits x N H) (b : Buffer t s N w D x)
    (room : N≤64*w*w) (hi : x.ix 2<x.ix 25) (hd : x.ix (slot col)<N)
    (hr : x.ix 23<N) (atBase : x.ix 25=StencilClipPatch.base x col) :
    ∃ y,Runs (lane t col scale border) x y (StencilClipPass.fee t N w) ∧
      Out s H col scale border x y N := by
  cases border with
  | true =>
    obtain ⟨y,g,o⟩:=StencilClipPass.run col scale bits b room hi hd hr atBase
    refine ⟨y,g,o.toKept,o.d,o.r,o.target,?_⟩
    intro i l;simpa [cell,StencilClipPass.result] using o.data i l
  | false =>
    obtain ⟨y,g,o⟩:=StencilClipLane.run col scale bits b room hi hr
    refine ⟨y,g.mono (by unfold StencilClipPass.fee;omega),o.toKept,o.d,o.r,o.target,?_⟩
    intro i l;simpa [cell] using o.data i l

#print axioms side
#print axioms turn
end WordField.Gate
