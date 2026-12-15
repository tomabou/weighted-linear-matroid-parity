import StencilRank

/-!
Executable width trigger for a rank addition. The loop tests the actual
counter in slot 9 against w-1 in slot 15. If full, the inlined reset
runs once and clears the count. Its updated width makes a second pass
impossible, regardless of the scratch value left in slot 15.
The cost is charged to the exact bit returned by FiveStoreBudget.tick.
-/
namespace StencilTick
open Lean.Grind ParityMachine StencilCode StencilRankLayout
open RollCode (Tape setI)
open RollKernel (Recipe)
open FiveStore (Store Vec width augment reset)
open FiveStoreBudget (tick rotate)
open TensorBlocks (Table)

variable {F P : Type} [Field F] [DecidableEq F] {x y : Tape F} {s : Store F}
  {u v : Vec F} {N w q e n k : Nat} {sh : TensorAVZ.Shape} {t : Table}
  (a : Recipe sh q e)

def prepare := RollCode.Cmd.seq (.atom (.mov 15 5)) (.atom (.dec 15))
def flush := StencilRepeat.cmd a ;;ₜ .atom (.set 9 0)
def check := Cmd.loop 15 9 (flush a)
def cmd := (.part StencilRankAppend.cmd ;;ₜ .part prepare) ;;ₜ check a
def program (pc : Nat) := emit (cmd a) pc
def fee (N w j : Nat) := 50*(N*w)+j*StencilRepeat.fee a N

theorem guard (p : Live t s N w x) :
    ∃ y, Runs (.part prepare) x y 2 ∧ Live t s N w y ∧ Stay t N x y ∧ y.ix 15=w-1 := by
  let z := RollCode.act (RollCode.act x (.mov 15 5)) (.dec 15)
  have f : StencilRank.Same x z := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro i hi
    simp only [z,RollCode.act,setI,put,show i≠15 by omega,ite_false]
  exact ⟨z,part ((RollCode.Runs.atom _ _).seq (RollCode.Runs.atom _ _)),
    ⟨StencilRank.same p.toReady f rfl,p.count⟩,StencilRank.keep p.toReady f,
    by simp [z,RollCode.act,setI,put,p.factors.inner]⟩

theorem zero (p : Ready t (reset s) N w x) :
    ∃ y, Runs (.atom (.set 9 0)) x y 1 ∧ Live t (reset s) N w y ∧ Stay t N x y := by
  have f : StencilRank.Same x (act x (.set 9 0)) := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro i hi
    simp only [act,setI,put,show i≠9 by omega,ite_false]
  exact ⟨_,Runs.atom _ _,⟨StencilRank.same p f rfl,rfl⟩,StencilRank.keep p f⟩

theorem resetRun (hu : w≤TensorAVZ.middle sh N) (p : Ready a.tab s N w x) :
    ∃ y, Runs (flush a) x y (StencilRepeat.fee a N+1) ∧
      Live a.tab (reset s) N w y ∧ Stay a.tab N x y := by
  have pos := Nat.lt_of_lt_of_le p.positive p.narrow
  obtain ⟨z,e,r,l⟩ := recycle a pos hu p.toRecyclable
  obtain ⟨y,f,g,m⟩ := zero r
  exact ⟨y,e.seq f,g,l.trans m⟩

theorem test (hu : w≤TensorAVZ.middle sh N) (p : Live a.tab s N w x) (guard : x.ix 15=w-1) :
    ∃ y, Runs (check a) x y ((rotate w s).2*StencilRepeat.fee a N+4) ∧
      Live a.tab (rotate w s).1 N w y ∧ Stay a.tab N x y := by
  have dim := p.count
  have pos := p.positive
  unfold rotate
  split
  next full =>
    obtain ⟨z,⟨j,g,l⟩,r,k⟩ := resetRun a hu p.toReady
    have go : x.ix 15<x.ix 9 := by omega
    have stop : z.ix 9≤z.ix 15 := by rw [r.count];exact Nat.zero_le _
    refine ⟨z,⟨_,.again go g (.stop stop),?_⟩,r,k⟩
    simp only [Nat.one_mul];omega
  next small =>
    have stop : x.ix 9≤x.ix 15 := by omega
    exact ⟨x,⟨_,.stop stop,by simp⟩,p,⟨Nat.le_refl _,fun _ _ _ => rfl,
      ⟨rfl,rfl⟩,fun _ _ => rfl,Nat.le_refl _⟩⟩

theorem run (hu : w≤TensorAVZ.middle sh N) (p : Live a.tab s N w x)
    (lt : width s<w) (args : StencilRankWrite.Arguments x u v N w) :
    ∃ y s' j, tick w s (.rank u v)=some (s',j) ∧
      Runs (cmd a) x y (fee a N w j) ∧ Live a.tab s' N w y ∧ width s'<w ∧
      Stay a.tab N x y := by
  obtain ⟨z,e,r,k⟩ := StencilRank.append p lt args
  obtain ⟨g,f,q',l,limit⟩ := guard r
  obtain ⟨y,h,b,m⟩ := test a hu q' limit
  have npos := Nat.lt_of_lt_of_le p.positive p.narrow
  have area := Nat.mul_pos npos p.positive
  refine ⟨y,(rotate w (augment s u v)).1,(rotate w (augment s u v)).2,rfl,
    (((part e).seq f).seq h).mono ?_,b,FiveStoreBudget.rotate_width _ p.positive,
    (k.trans l).trans m⟩
  unfold fee
  omega

theorem explicit (hu : w≤TensorAVZ.middle sh N) (p : Live a.tab s N w x) :
    ∃ y, tick w s .reset=some (reset s,1) ∧
      Runs (flush a) x y (StencilRepeat.fee a N+1) ∧
      Live a.tab (reset s) N w y ∧ Stay a.tab N x y := by
  obtain ⟨y,h,b,m⟩ := resetRun a hu p.toReady
  have no : ¬ (0<w ∧ w≤width (reset s)) := by
    change ¬ (0<w ∧ w≤0)
    omega
  refine ⟨y,?_,h,b,m⟩
  simp [tick,FiveStore.step,rotate,no,FiveStoreBudget.force]

variable [IntModule P] [LE P] [DecidableLE P]

theorem segment (hu : w≤TensorAVZ.middle sh N) (p : Live a.tab s N w x)
    (lt : width s<w) (args : StencilRankWrite.Arguments x u v N w)
    (sc : ParityCode.Scalars P) (input : ParityCode.Input F P) (ctrl : ParityCode.Ctrl F P)
    (front back : ParityCode.Program) :
    ∃ y s' j k, tick w s (.rank u v)=some (s',j) ∧
      ParityRectRun.Segment (ParityCode.code (front ++ program a front.length ++ back) sc input)
        (RollCode.pack ctrl x front.length) (RollCode.pack ctrl y (front.length+size (cmd a))) k ∧
      k≤fee a N w j ∧ Live a.tab s' N w y ∧ width s'<w ∧ Stay a.tab N x y := by
  obtain ⟨y,s',j,e,h,b⟩ := run a hu p lt args
  obtain ⟨k,seg,cap⟩ := bounded sc input h ctrl front back
  exact ⟨y,s',j,k,e,seg,cap,b⟩

#print axioms test
#print axioms run
#print axioms explicit
#print axioms segment
end StencilTick
