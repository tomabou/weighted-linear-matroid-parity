import PortTwinRun
import PortChartContactFoundation
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The contact is the actual signed two-root exit. Neither a
forward-only invariant nor a chosen inverse is required. -/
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

open StencilClipSpec (agrees)
open PortChart.Exit (Harvest Annotated swapOrder)
open ForestLine.Executable (Proposal)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {h : Harvest F P}

theorem axes (h : Harvest F P) :
    h.front.desk.shelf.rows.Perm h.board.beforeRows ∧
    h.front.desk.shelf.cols.Perm h.board.beforeCols :=
  ⟨(swapOrder h.front.desk.shelf.D h.walk).append_left _,
    (swapOrder h.front.desk.shelf.E h.walk).append_left _⟩

theorem marks (ok : h.Contact sc u) (k : Nat) (e : k∈h.board.new) :
    inside (h.board.active k)=h.board.zones k := by
  have i := ok.annotation.indexed (ok.annotation.all.subset (List.mem_append_right _ e))
  funext j
  exact Bool.eq_iff_iff.mpr ((inside_eq _ _).trans (i.2.same _))

theorem sources (ok : h.Contact sc u) (q : Gate Nat) (e : q∈h.board.newGates) :
    let b := h.board
    (b.tags b.matching).src q.row∈b.beforeRows ∧
    b.matching ((b.tags b.matching).src q.row)∈b.beforeCols := by
  have ann := ok.annotation
  have l := ann.labels.labels
  have d := ann.schedule.fromRow q e
  have r := (ann.only.1.row _ d).1
  constructor
  · rcases List.mem_append.mp d with on|on
    · exact List.mem_append_left _ (l.old.mem_iff.mpr (List.mem_append_right _ on))
    exact List.mem_append_right _ (List.mem_append_right _ on)
  rcases List.mem_append.mp r with on|on
  · exact List.mem_append_left _ (l.enter on)
  exact List.mem_append_right _ (List.mem_append_right _ on)

abbrev Site (t : Table) (u : Input F P) (s : Store F) (M A J : Nat) (x : Ctrl F P)
    (h : Harvest F P) :=
  InputState t u s M A J x (h.board.tags h.board.matching) h.board.matching h.board.newGates

abbrev Built (t : Table) (u : Input F P) (s s₂ : Store F) (M A J : Nat) (x y : Ctrl F P)
    (h : Harvest F P) (j : Nat) :=
  Output t u s s₂ M A J x y (h.board.tags h.board.matching) h.board.matching h.board.newGates j

theorem Output.contact (ok : h.Contact sc u) (o : Built t u s s₂ M A J x y h j)
    (e : agrees h.front.desk.shelf.M (eval s) h.front.desk.shelf.rows h.front.desk.shelf.cols) :
    agrees (h.board.installed h.board.matching) (eval s₂) h.board.src
      (h.board.beforeCols++h.board.T) := by
  have before : agrees h.board.M (eval s) h.board.beforeRows h.board.beforeCols :=
    fun i r j c=>e i ((axes h).1.symm.subset r) j ((axes h).2.symm.subset c)
  exact o.matrix before (fun q v=>(sources ok q v).1) (fun q v=>(sources ok q v).2)

theorem contactRun (B : Recipe .rect (2*l) (4*l+1)) (ok : h.Contact sc u)
    (r : Site B.tab u s M A J x h)
    (e : agrees h.front.desk.shelf.M (eval s) h.front.desk.shelf.rows h.front.desk.shelf.cols) :
    ∃ y s₂ j, Runs sc u (cmd B) x y (fee B u.n h.board.new.length j) ∧
      Built B.tab u s s₂ M A J x y h j ∧
      agrees (h.board.installed h.board.matching) (eval s₂) h.board.src
        (h.board.beforeCols++h.board.T) := by
  obtain ⟨y,b,j,d,f⟩ := run B sc r ok.annotation.schedule.order
  have len : h.board.newGates.length=h.board.new.length := by simp [Proposal.newGates,ParityConnect.reserved]
  rw [len] at d
  exact ⟨y,b,j,d,f,Output.contact ok f e⟩

#print axioms marks
#print axioms Output.contact
#print axioms contactRun
end PortTwin

