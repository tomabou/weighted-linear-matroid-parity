import StencilPullBank

/-! Retag a live representation after clearing a single owner family.
Only the coefficient bank and its matching selector bank change. The
first extracted vector survives in scratch, and the other immediately
follows it. The directory therefore survives without reconstruction. -/
namespace StencilDetach
open Lean.Grind StencilCode StencilPort StencilRankLayout StencilIndexState
  StencilPull StencilPullLoop StencilPullBank StencilQuiet
open StencilModel (src)
open RollCode (Tape)
open FiveStore (Store Vec takeCoeff augment)
open TensorBlocks (Table)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {s : Store F} {col : Bool} {d i N w D : Nat} {t : Table}

def cleared (s : Store F) (d : Nat) (col : Bool) :=
  if col then {s with right := FiveStore.clear s.right d}
  else {s with left := FiveStore.clear s.left d}
def u (s : Store F) (d : Nat) (col : Bool) : Vec F :=
  if col then StencilSlice.vector s d true else takeCoeff s.left d
def v (s : Store F) (d : Nat) (col : Bool) : Vec F :=
  if col then takeCoeff s.right d else StencilSlice.vector s d false
def op (F : Type) (d : Nat) (col : Bool) : FiveStore.Op F :=
  if col then .retireCol d else .retireRow d

theorem operation (s : Store F) (d : Nat) (col : Bool) :
    FiveStore.step s (op F d col)=some (augment (cleared s d col) (u s d col) (v s d col)) := by
  cases col <;> rfl

omit [DecidableEq F] in
theorem stays (p : Live t s N w x) (r : Frame t N x y) : Stay t N x y := by
  have := p.free
  have := p.order.base
  have := p.factors.leftSpace
  have := p.order.left
  have := p.order.right
  have := RollRowRoute.floor t
  exact ⟨Nat.le_of_eq (r.fixed _ (by omega)).symm,
    fun _ l h => r.mem _ (by omega) (by omega) (by omega),
    ⟨r.fixed _ (by omega),r.fixed _ (by omega)⟩,fun _ h => r.fixed _ (by omega),
    Nat.le_of_eq (r.fixed _ (by omega)).symm⟩

omit [DecidableEq F] in
theorem unchanged (p : Live t s N w x) (r : Hold x y) : Stay t N x y :=
  stays p ⟨r.pins p,fun _ l h _ => r.mem _ l h⟩

omit [DecidableEq F] in
theorem frame (p : Live t s N w x)
    (r : Result (bank t N D d col x) N d (side s col) x y) : Frame t N x y := by
  have := low t
  have := p.free
  have := p.apart
  have := p.order.left
  have := p.order.right
  refine ⟨?_,?_⟩
  · intro k h
    apply r.fixed _ (by unfold Base;omega)
    cases col <;> simp [bank,lhs,rhs,Outside] <;> omega
  intro k _ lt loc
  apply r.stable
  · cases col <;> simp [bank,lhs,rhs,Outside] <;> omega
  cases col <;> simp [bank,lhs,rhs,Outside] <;> omega

omit [DecidableEq F] in
theorem clear_left (p : Live t s N w x) (r : Result (lhs t N D d x) N d s.left x y) :
    Live t (cleared s d false) N w y := by
  have ft := frame (col:=false) p r
  have := p.apart
  have := p.free
  have := (headroom t).1
  have := p.order.left
  have := p.order.right
  have := p.factors.leftSpace
  refine ft.live (a:=cleared s d false) p rfl rfl ?_ p.right r.owners ?_ r.weights ?_
  · intro i hi
    change src (FiveStore.clear s.left d) i<N
    rw [StencilCut.src_clear]
    split
    · exact hi
    exact p.left _ hi
  · intro j hj
    rw [r.fixed _ (by unfold Base;omega) (by simp only [Outside,lhs];omega)]
    exact p.cols j hj
  intro i hi
  have old := (p.rightCoeff i hi).2.2
  rw [r.stable _ (by simp only [Outside,lhs];omega) (by simp only [Outside,lhs];omega)]
  exact old

omit [DecidableEq F] in
theorem clear_right (p : Live t s N w x) (r : Result (rhs t N D d x) N d s.right x y) :
    Live t (cleared s d true) N w y := by
  have ft := frame (col:=true) p r
  have := p.apart
  have := p.free
  have := (headroom t).1
  have := p.order.left
  have := p.order.right
  have := p.factors.leftSpace
  refine ft.live (a:=cleared s d true) p rfl rfl p.left ?_ ?_ r.owners ?_ r.weights
  · intro i hi
    change src (FiveStore.clear s.right d) i<N
    rw [StencilCut.src_clear]
    split
    · exact hi
    exact p.right _ hi
  · intro i hi
    rw [r.fixed _ (by unfold Base;omega) (by simp only [Outside,rhs];omega)]
    exact p.rows i hi
  intro i hi
  have old := (p.leftCoeff i hi).2.2
  rw [r.stable _ (by simp only [Outside,rhs];omega) (by simp only [Outside,rhs];omega)]
  exact old

structure Prepared (t : Table) (s : Store F) (col : Bool) (N w D d : Nat) (x y : Tape F) : Prop where
  live : Live t (cleared s d col) N w y
  idx : Indexed t N w D y
  frame : Stay t N x y
  marker : y.ix 7=y.ix 2+N
  sample : ∀ i, i<N → y.mem (y.ix 2+i)=StencilSlice.vector s d col i
  coeff : ∀ i, i<N → y.mem (y.ix 2+N+i)=takeCoeff (side s col) d i

def cmd (t : Table) (col : Bool) := StencilGather.cmd t col ;;ₜ StencilPullBank.cmd t col
def fee (N w : Nat) := StencilGather.fee N w + StencilPullBank.fee N

theorem run (col : Bool) (p : Live t s N w x) (q : Indexed t N w D x)
    (room : N≤64*w*w) (hd : d<N) (key : x.ix 20=D+d*9) :
    ∃ y, Runs (cmd t col) x y (fee N w) ∧ Prepared t s col N w D d x y := by
  obtain ⟨z,g,f⟩ := StencilGather.run col p q room hd key
  have hold := f.hold
  have live := hold.live p
  have idx := hold.indexed p q
  have fresh := hold.fixed 2 (by unfold Fixed;decide)
  have out : z.ix 7=z.ix 2+N := by rw [f.output,fresh]
  obtain ⟨y,h,r⟩ := StencilPullBank.run col live idx hd ⟨f.zero,out,f.target,f.origin⟩
  have b := frame live r
  have hi := live.free
  have sep := live.apart
  have large := (headroom t).1
  have l := live.order.left
  have a := live.order.right
  have u := live.factors.leftSpace
  have ff : y.ix 2=z.ix 2 := b.fixed 2 (by omega)
  have dest : (bank t N D d col z).output=z.ix 2+N := by cases col <;> rfl
  refine ⟨y,g.seq h,?_,indexed b.fixed live idx,(unchanged p hold).trans (stays live b),?_,?_,?_⟩
  · cases col
    · exact clear_left live r
    exact clear_right live r
  · rw [ff,r.fixed 7 (by unfold Base;decide) (by cases col <;> simp [bank,lhs,rhs,Outside] <;> omega)]
    exact out
  · intro i h
    rw [ff,r.stable _ (by unfold Outside;omega)
      (by cases col <;> simp [bank,lhs,rhs,Outside] <;> omega),fresh]
    exact f.done i h
  intro i h
  rw [ff,←dest]
  exact r.output i h

#print axioms operation
#print axioms frame
#print axioms run
end StencilDetach
