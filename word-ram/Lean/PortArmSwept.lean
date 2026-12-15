import PortChartSweepMachine
import PortChartMotionBand
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Protect the support of occupied sparse descriptor slots even at dead labels.
A descriptor with zero numerical coefficient is still a descriptor. -/
namespace PortChart.Exit.Sweeper
open Lean.Grind ParityCode ParityPrice
open FiveStore (Store eval dense width)
open FiveStoreBudget (tick)
open StencilRelink (Buffer Frame)
open StencilShearLoop (Args fee cmd)
open RollCode (Tape)
open TensorBlocks (Table)
open PortOwnership (Owned Rules)
open ForestLine.Executable (Desk Frontline Shelf Book Cutout)
open ForestLine (Touch)
open ParityProjection (perform turn)
variable {F P : Type} {i j r d : Nat} {s z : Frontline F P}
  {a : Desk F P} {store post : Store F} {t : Table} {N b D : Nat} {x : Tape F}
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

def Present (a : Desk F P) (store : Store F) :=
  Owned store (fun i _ => i∈a.shelf.axes)

variable [Field F] in
def Complete (s : Frontline F P) (store : Store F) :=
  Realized s store ∧ Present s.desk store

variable [Field F] in
theorem Complete.initial (s : Frontline F P) :
    Complete s (FiveStore.initial s.desk.shelf.M) := by
  refine ⟨⟨?_,.initial _⟩,.initial _⟩
  exact fun _ _ _ _=>by simp [FiveStore.eval,FiveStore.initial,FiveStore.act,FiveStore.dot,FiveStore.sparse,AddCommMonoid.add_zero]

theorem aimed {xs : List Nat} {e : Cue} (m : e∈deck s xs) : e.target∈xs := by
  induction xs with
  | nil => simp [deck] at m
  | cons i xs ih =>
    rw [deck] at m
    cases h : stage s i <;> rw [h] at m
    all_goals
      first
      | exact List.mem_cons_of_mem _ (ih m)
      | rcases List.mem_cons.mp m with rfl|m
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih m)

variable [Field F] [DecidableEq F]

theorem Plays.support {es : List Cue} (e : Plays N store es post)
    (live : Present a store) (ok : ∀ c∈es,c.target∈a.shelf.axes) :
    Present a post := by
  induction e with
  | stop => exact live
  | @fire st mid final c cs _ fire _ ih =>
    apply ih _ (fun j m=>ok j (List.mem_cons_of_mem _ m))
    exact PortOwnership.Owned.grafted live
      (fun i m=>by rw [List.mem_singleton.mp m];exact ok c List.mem_cons_self) fire

namespace Driver
variable [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {u : ParityCode.Input F P} {w : Books P} {xs : List Nat}

variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem sweepComplete (h : Station sc u s w) (calm : s.desk.s.Calm s.desk.shelf.M)
    (buf : Buffer t store N b D x) (room : N≤64*b*b)
    (repr : Complete s store) (space : Within N s) (input : Input D x (deck s (order s))) :
    ∃ y post, StencilCode.Runs (program t) x y (price t b s.width) ∧
      Buffer t post N b D y ∧ Frame t N D x y ∧ y.ix 25=x.ix 26 ∧
      Complete (sweep s) post ∧ width post=width store ∧
      Station sc u (sweep s) w ∧ Clear (sweep s) := by
  obtain ⟨trail,clear,size⟩ := doneOnce h calm
  obtain ⟨post,path,fin,len⟩ := trail.plays repr.1 space
  obtain ⟨y,exec,p,q,done⟩ := loop path buf room input
  have bound := deckSize s (order s)
  rw [size] at bound
  have supported : Present (sweep s).desk post := by
    unfold Present
    rw [trail.structural.2.2.2.1]
    exact path.support repr.2 (fun c m=>(List.mergeSort_perm _ _).mem_iff.mp (aimed m))
  exact ⟨y,post,exec.mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) _),p,q,done,
    ⟨fin,supported⟩,len,trail.after.1,clear⟩

#print axioms sweepComplete
end Driver
end PortChart.Exit.Sweeper
