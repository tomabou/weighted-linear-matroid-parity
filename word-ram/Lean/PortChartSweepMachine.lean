import PortChartSweepSwitch

/-! Fixed-code complete strict sweep. The descriptor stream has at most as many cards as there are axes. Cost includes parsing both orientations, all matrix reads, coefficient installations, and loop branches. No rank edit or reset is needed inside the sweep. -/
namespace PortChart.Exit.Sweeper
open Lean.Grind ParityCode ParityPrice
open FiveStore (Store eval dense width)
open FiveStoreBudget (tick)
open StencilRelink (Buffer Frame)
open StencilShearLoop (Args fee cmd)
open RollCode (Tape)
open TensorBlocks (Table)
open PortOwnership (Owned)
open ForestLine.Executable (Desk Frontline Shelf)
open ForestLine (Touch)
open ParityProjection (perform turn)
variable {F P : Type} [Field F] {i j r d : Nat} {s z : Frontline F P}
  {a : Desk F P} {store post : Store F} {t : Table} {N b D : Nat} {x : Tape F}
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

namespace Driver
open StencilCode ParityMachine
open StencilShearScalar (Labels)
open RollCode (setI)
open StencilPort (header)
variable {v y : Tape F} {e : Cue} {cs : List Cue} {m j' : Nat}

variable [DecidableEq F]

def program (t : Table) := StencilCode.Cmd.loop 25 26 (body t)
def price (t : Table) (b n : Nat) := n*(StencilShearLoop.factor t*b)+1

theorem rate (t : Table) (pos : 0<b) :
    StencilShearOne.fee t b+16≤StencilShearLoop.factor t*b := by
  have extra := Nat.le_mul_of_pos_right (15*(header t+8)) pos
  unfold StencilShearOne.fee StencilShearScalar.fee StencilShearApply.fee StencilRawRead.cost
    StencilRead.cost StencilShearPointer.cost StencilShearLane.fee StencilShearLoop.factor
  rw [Nat.add_mul]
  omega

theorem loop (path : Plays N store cs post)
    (buf : Buffer t store N b D x) (room : N≤64*b*b) (input : Input D x cs) :
    ∃ y, StencilCode.Runs (program t) x y (price t b cs.length) ∧
      Buffer t post N b D y ∧ Frame t N D x y ∧ y.ix 25=x.ix 26 := by
  induction path generalizing x with
  | stop =>
    have done := input.stop
    rw [List.length_nil,Nat.mul_zero,Nat.add_zero] at done
    exact ⟨x,⟨_,.stop (Nat.le_of_eq done),by simp [price]⟩,buf,
      ⟨Nat.le_refl _,fun _ _ _=>rfl,⟨rfl,rfl⟩,fun _ _ _=>rfl,Nat.le_refl _⟩,done.symm⟩
  | @fire st tmp final e es legal ok _ ih =>
    have up : x.ix 25<x.ix 26 := by rw [input.stop,List.length_cons];omega
    obtain ⟨v,⟨k,exec,salary⟩,after,frame,progress⟩ := step input buf room legal ok
    obtain ⟨y,⟨l,tail,paid⟩,finish,fr,last⟩ := ih after (input.tail progress)
    refine ⟨_,⟨_,.again up exec tail,?_⟩,finish,frame.trans fr,last.trans (progress.fixed _ (.inl rfl))⟩
    have := rate t buf.live.positive
    rw [List.length_cons,price,Nat.succ_mul]
    unfold price at paid
    omega

variable [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {u : ParityCode.Input F P} {w : Books P} {xs : List Nat}

theorem playback (path : Pass sc u w s xs z)
    (buf : Buffer t store N b D x) (room : N≤64*b*b)
    (repr : Realized s store) (space : Within N s) (input : Input D x (deck s xs)) :
    ∃ y post, StencilCode.Runs (program t) x y (price t b xs.length) ∧
      Buffer t post N b D y ∧ Frame t N D x y ∧ y.ix 25=x.ix 26 ∧
      Realized z post ∧ width post=width store := by
  obtain ⟨post,plays,fin,stable⟩ := path.plays repr space
  obtain ⟨y,exec,p,q,done⟩ := loop plays buf room input
  exact ⟨_,_,exec.mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ (deckSize s xs)) _),
    p,q,done,fin,stable⟩

variable [Std.IsLinearOrder P] [OrderedAdd P]
theorem sweepRun (h : Station sc u s w) (calm : s.desk.s.Calm s.desk.shelf.M)
    (buf : Buffer t store N b D x) (room : N≤64*b*b)
    (repr : Realized s store) (space : Within N s) (input : Input D x (deck s (order s))) :
    ∃ y post, StencilCode.Runs (program t) x y (price t b s.width) ∧
      Buffer t post N b D y ∧ Frame t N D x y ∧ y.ix 25=x.ix 26 ∧
      Realized (sweep s) post ∧ width post=width store ∧
      Station sc u (sweep s) w ∧ Clear (sweep s) := by
  obtain ⟨trail,clear,size⟩ := doneOnce h calm
  obtain ⟨y,post,exec,p,q,done,exact',rank⟩ := playback trail buf room repr space input
  rw [size] at exec
  exact ⟨y,post,exec,p,q,done,exact',rank,trail.after.1,clear⟩

#print axioms rate
#print axioms loop
#print axioms sweepRun
end Driver
end PortChart.Exit.Sweeper
