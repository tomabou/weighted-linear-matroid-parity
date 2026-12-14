import PortSeatPublish
/-! Re-open after a temporary stripe run without any read from the overwritten card word. -/
namespace PortSeat
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Book Frontline Shelf Desk)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Form (Raw Patch fixed)
open PortGauge.Trim (rawMove Region)
open PortArm.Stack (Keep)
open PortRoster (Roster Layout Slot Encoded Shows)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {xs ys rs cs : List Nat} {f : Frontline F P} {a : Desk F P} {g : Shelf F}
  {p₀ : Region}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

open PortController (grand)
open PortChart.Exit (Books graph Vault)
open PortChart.Exit.Reopen (headKey bud tip cabin role marker desk stage)
open PortRecordStart (classAt xorWord)
open PortRole (Words bank)
open PortClockShift (code)
open PortScanArena (Arena mark)
open PortFreshBank (Space)
open PortArm (Directory slot owner)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open ParityPrice (Lex)
variable {w : Books P} {routes : Nat→List Nat} {origin : Lex P}
open PortGauge.Reroll (takeWord takeWordRun)
open PortArm.Donor renaming bank → tagBank
open PortChart.Exit (Harvest)
open PortChart.Exit.Reopen
open PortChart.Exit.Reopen.Gauge (Pick Tray traverse visit)
open PortChart.Exit.Reopen.Gauge.Heritage (Log initialLog record listAt port write)
open PortChart.Exit.Compact (Alias paths ledger)
variable {a₀ b₀ : Alias} {f₀ : Pick F} {log₀ : Log F} {vis : Nat→Bool}
  {js : List (Nat × Option Nat)} {h : Harvest F P}
variable {pick : Option Nat} {O I : Nat}
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortChart.Exit (reserve rack roster)
open PortChart.Exit.Reopen.Gauge.Heritage (nextRoutes selector)
open PortChart.Exit.Compact (address)
open PortGauge.Trim (Logged)
open PortGauge.Trim.Pack (Mappings Stamped forward)
open PortGauge.Reroll (control controlFloor)
open PortGauge.Trim.Yard (Fenced vault)
open PortGauge.Trim.Pack (Seal)
open PortGauge.Trim.Yard (vaultFee locate locateRun)
open FiveBound (width)

theorem Shift.relocate (a : Shift x y O H B E) (b : Shift y z D L B E)
    (low : D≤O) (high : L≤O) (fi : O≤H) : Shift x z D H B E :=
  ⟨fun _ l g e=>(b.keep _ l (by omega) e).trans (a.keep _ l (by omega) e),b.field.trans a.field,
    b.val.trans a.val,b.res.trans a.res⟩

theorem Shift.pad (a : Shift x y O H B E) (b : Untouched y z 10 43) : Shift x z O H B E :=
  ⟨fun _ l g e=>(b.same _ l).trans (a.keep _ l g e),b.field.trans a.field,
    b.val.trans a.val,b.res.trans a.res⟩

theorem Shift.low (a : Shift x y O H B E) (lo : R≤O) (hi : R≤B) :
    ∀j,j<10 ∨ 43<j→j<R→y.index j=x.index j :=
  fun _ l g=>a.keep _ l (.inl (by omega)) (.inl (by omega))

theorem Shift.space (a : Shift x y O H B E) (lo : R≤O) (hi : R≤B)
    (ar : Arena t u R x) (sp : Space t u x) :
    Space t u y ∧ Arena t u R y := by
  have h₀:=ar.above
  have h₁:=PortScanArena.order t u
  have h₂:=PortFreshBank.before t u
  have keep:=a.low lo hi
  have stamp:=keep (header t+1) (by omega) (by omega)
  exact ⟨⟨⟨(keep _ (by omega) (by omega)).trans sp.dim,(keep _ (by omega) (by omega)).trans sp.pairs,
    sp.small,by rw [stamp];exact sp.room⟩,(keep _ (by omega) (by omega)).trans sp.rank,
    by rw [stamp];exact sp.high,sp.even,sp.legal⟩,
    ⟨ar.above,by rw [stamp];exact ar.safe,
      (keep _ (by omega) (by omega)).trans ar.first,(keep _ (by omega) (by omega)).trans ar.last⟩⟩

theorem Shift.controls (a : Shift x y O H B E) (lo : R≤O) (hi : R≤B)
    (gap : control t n+17≤R) (c : PortGauge.Trim.Words x (control t n) p₀) :
    PortGauge.Trim.Words y (control t n) p₀ := by
  have:=controlFloor t n
  exact PortGauge.Trim.held c (fun _ m v=>a.low lo hi _ (by omega) (by omega))

theorem Shift.liftRank (a : Shift x y O p₀.T p₀.B p₀.E) (lo : R≤O) (hi : R≤p₀.B)
    (gap : control t u.n+17≤R) (c : Rank t u p₀ x g)
    (ar : Arena t u R x) (sp : Space t u x) (floor : p₀.T≤p₀.X) (stop : p₀.E≤p₀.X) :
    Rank t u p₀ y g := by
  have:=controlFloor t u.n
  have:=StencilPivotWindow.ceiling t
  have:=c.above
  have:=PortFreshBank.before t u
  have:=PortScanArena.order t u
  exact ⟨(a.space lo hi ar sp).1.toLayout,(a.low lo hi _ (by decide) (by omega)).trans c.size,
    a.controls lo hi gap c.ctrl,c.above,c.split,c.last,rawMove c.names
      (fun _ l _=>a.keep _ (by omega) (.inr (by omega)) (.inr (by omega))),c.bounded,c.clear⟩

theorem pinned (s : Stamped x N w a₀ b₀ B D M xs) (q : E≤M)
    (size : B+7*xs.length=E) (hold : ∀j,j<xs.length→y.index (B+7*j+3)=x.index (B+7*j+3)) :
    Pinned y N E B (xs.map b₀.put) := by
  induction xs generalizing B M D with
  | nil => trivial
  | cons k ks ih =>
    rw [List.length_cons] at size hold
    have e : y.index (B+3)=x.index (B+3):=by
      simpa only [Nat.mul_zero,Nat.add_zero] using! hold 0 (by omega)
    refine ⟨?_,ih s.2 (by omega) (by omega) ?_⟩
    · rw [e,s.1.ptr];exact q
    intro j l
    have m:=hold (j+1) (by omega)
    rw [Nat.mul_succ,show B+(7*j+7)=B+7+7*j by omega] at m
    exact m
#print axioms Shift.relocate
#print axioms Shift.pad
#print axioms Shift.low
#print axioms Shift.space
#print axioms Shift.controls
#print axioms Shift.liftRank
#print axioms pinned

end PortSeat
