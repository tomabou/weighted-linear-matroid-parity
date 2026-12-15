import StencilIndexLive
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Raw label interface: registers 20 and 21 contain i and j, not pointers,
and return value is in field register 1. Only the static table-dependent
offset H+8 is used. Full liveness of the store and its index is retained
for a sequence of such queries. No address arithmetic primitive is used.
-/
namespace StencilRawRead
open Lean.Grind StencilCode StencilIndexLive StencilIndexState StencilRankLayout
open StencilPort ParityMachine
open RollCode (Tape pack setI)
open TensorBlocks (Table)
open FiveStore (Store)

def init (t : Table) : List Atom := [.set 7 (header t+8),.set 8 0]
def step : List Atom := [.inc 20,.inc 21,.inc 8]
def load : List Atom := [.get 20 20,.get 21 21]
def handles (t : Table) := (block (init t) ;;ₜ .loop 8 7 (block step)) ;;ₜ block load
def cmd (t : Table) := handles t ;;ₜ StencilRead.cmd
def cost (t : Table) (w : Nat) := 5*(header t+8)+5+StencilRead.cost w

variable {F P : Type} [Field F] [DecidableEq F] {x y : Tape F}
  {N w D i j : Nat} {t : Table} {s : Store F}

structure Keep (x y : Tape F) : Prop where
  stable : Stable x y
  count : y.ix 9=x.ix 9
  mem : y.mem=x.mem

structure State (x y : Tape F) (t : Table) (l : Nat) : Prop extends Keep x y where
  bound : y.ix 7=header t+8
  progress : y.ix 8=l
  first : y.ix 20=x.ix 20+l
  second : y.ix 21=x.ix 21+l

omit [DecidableEq F] in
theorem next {l : Nat} (h : State x y t l) :
    State x (after y step) t (l+1) := by
  refine ⟨⟨?_,h.count,h.mem⟩,h.bound,?_,?_,?_⟩
  · intro k hi
    simpa [step,after,act,setI,put,show k≠8 by omega,show k≠20 by omega,show k≠21 by omega]
      using h.stable k hi
  all_goals simp [step,after,act,setI,put,h.progress,h.first,h.second,Nat.add_assoc]

theorem resolve (h : Labeled t N D x) (hi : x.ix 20<N) (hj : x.ix 21<N) :
    ∃ y, Runs (handles t) x y (5*(header t+8)+5) ∧ Keep x y ∧
      y.ix 20=D+x.ix 20*9 ∧ y.ix 21=D+x.ix 21*9 := by
  have first : State x (after x (init t)) t 0 := by
    refine ⟨⟨?_,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
    intro k hk
    simp [init,after,act,setI,put,show k≠7 by omega,show k≠8 by omega]
  obtain ⟨u,e,r⟩ := iterate (i:=8) (j:=7) (n:=header t+8) (k:=3) (body:=block step)
    (fun l y => State x y t l) first
    (fun _ lt z g => ⟨by rw [g.progress,g.bound];exact lt,_,straight z step,next g⟩)
    (fun z g => by rw [g.progress,g.bound];exact Nat.le_refl _)
  have low := (headroom t).1
  have f : u.ix (u.ix 20)=D+x.ix 20*9 := by
    rw [r.first,Nat.add_comm (x.ix 20),r.stable _ (by omega),h.2 _ hi]
  have g : u.ix (u.ix 21)=D+x.ix 21*9 := by
    rw [r.second,Nat.add_comm (x.ix 21),r.stable _ (by omega),h.2 _ hj]
  have ne : u.ix 21≠20 := by have := r.second;omega
  refine ⟨_,(((straight x (init t)).seq e).seq (straight u load)).mono ?_,
    ⟨?_,r.count,r.mem⟩,f,?_⟩
  · simp [init,load];omega
  · intro k hk
    simpa [load,after,act,setI,put,show k≠20 by omega,show k≠21 by omega]
      using r.stable k hk
  simp [load,after,act,setI,put,ne,g]

theorem run (idx : Indexed t N w D x) (live : Live t s N w x)
    (room : N≤64*w*w) (hi : x.ix 20<N) (hj : x.ix 21<N) :
    ∃ y, Runs (cmd t) x y (cost t w) ∧ StencilRead.Output s (x.ix 20) (x.ix 21) x y ∧
      Live t s N w y ∧ Indexed t N w D y := by
  obtain ⟨z,f,r,li,lj⟩ := resolve idx.labels hi hj
  have idz := idx.keep r.stable
  have lz : Live t s N w z := by
    have := live.free
    have := live.apart
    have := (headroom t).1
    apply Kept.live _ live
    refine ⟨?_,fun i _ => congrFun r.mem i⟩
    intro i ok
    by_cases c : i=9
    · subst i;exact r.count
    exact r.stable i (by unfold keptAt at ok;omega)
  obtain ⟨y,g,out⟩ := StencilRead.run idz.built lz room hi hj li lj
  have final : StencilRead.Output s (x.ix 20) (x.ix 21) x y := by
    refine ⟨out.read,?_,fun i h => (out.stable i h).trans (congrFun r.mem i)⟩
    intro k ok
    rw [out.fixed _ ok]
    by_cases c : k=9
    · subst k;exact r.count
    exact r.stable k (by omega)
  exact ⟨y,f.seq g,final,readLive live idx.eligible final,
    idx.keep (fun _ ok => final.fixed _ (by omega))⟩

variable [IntModule P] [LE P] [DecidableLE P]
theorem segment {n : Nat} (idx : Indexed t (64*n) (FiveBound.width n) D x)
    (live : Live t s (64*n) (FiveBound.width n) x)
    (hi : x.ix 20<64*n) (hj : x.ix 21<64*n)
    (sc : ParityCode.Scalars P) (u : ParityCode.Input F P) (ctrl : ParityCode.Ctrl F P)
    (front back : ParityCode.Program) :
    ∃ y j, ParityRectRun.Segment
      (ParityCode.code (front++emit (cmd t) front.length++back) sc u)
      (pack ctrl x front.length) (pack ctrl y (front.length+size (cmd t))) j ∧
      j≤cost t (FiveBound.width n) ∧ StencilRead.Output s (x.ix 20) (x.ix 21) x y ∧
      Live t s (64*n) (FiveBound.width n) y ∧ Indexed t (64*n) (FiveBound.width n) D y := by
  have room : 64*n≤64*FiveBound.width n*FiveBound.width n := by
    rw [Nat.mul_assoc,←Nat.pow_two]
    exact Nat.mul_le_mul_left _ (FiveBound.width_cover n)
  obtain ⟨y,e,h⟩ := run idx live room hi hj
  obtain ⟨j,g,l⟩ := bounded sc u e ctrl front back
  exact ⟨y,j,g,l,h⟩

#print axioms resolve
#print axioms run
#print axioms segment
end StencilRawRead
