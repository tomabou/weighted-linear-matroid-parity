import PortSeedPC
import PortRosterSelect
import PortBitmapCompact
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Lifting the old-interior walk into selected flags. The merge
preserves the global chart, vacancy list, and the active unselected
sides. Stale selected flags are immaterial. -/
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

open PortGauge.Reroll (control)
open PortFreshBank (top)
open PortChart.Exit (Harvest)
open StencilClipSpec (agrees)
open PeelArray (Block)
open RollCode (Tape)
variable {R C L : List Nat} {h : Harvest F P} {Y : Tape F}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
open PortPivot (Bid)
open PortRoster (Roster)
open PortPrefix (Book)
open PortLedger (Record)
open PortWalkPath (Prepared)
open BoardCalendar (Log)
open PortBill (lines)
open PortTrace (Schedule)
variable {q : Log F P} {e : Record} {S : Labels} {v : Book F P} {r₀ : Roster}
  {q₀ : Bid} {pool : List Nat}
open PortRoster (Roster Layout Encoded Shows)
open PortRoster.Picks (selected)
open PortBitmap (order)
open ParityPriceDigits (count)

theorem member (ok : h.Contact sc u) :
    h.board.X⊆h.front.desk.shelf.rows ∧ h.board.Y⊆h.front.desk.shelf.cols := by
  constructor
  · intro i hi
    apply (axes h).1.symm.subset
    rcases List.mem_append.mp hi with on|on
    · exact List.mem_append_left _ (ok.annotation.labels.labels.old.mem_iff.mpr (List.mem_append_right _ on))
    exact List.mem_append_right _ (List.mem_append_right _ on)
  intro j hj
  apply (axes h).2.symm.subset
  rcases List.mem_append.mp hj with on|on
  · exact List.mem_append_left _ (ok.annotation.labels.labels.enter on)
  exact List.mem_append_right _ (List.mem_append_right _ on)

theorem Frame.loaded (f : PortRoster.Frame t u x y)
    (h : Prepared t u q₀ S v s x r₀ q pool e) {r' : Roster}
    (reg : Encoded t u r' y) (full : Shows (physical u.n) r' false q.desk.shelf.rows q.desk.shelf.cols) :
    Prepared t u q₀ S v s y r' q pool e := by
  have a := h.resident
  have b := h.loaded.space
  have lo := PortRoster.bounds t u
  have hi := (PortRoster.regions t u).bitmap
  have bp := (PortRoster.regions t u).labels
  have low := (PortRoster.regions t u).flags
  have l : PortFreshBank.base t u=extent t u+64*u.n := rfl
  have top : y.index (header t+1)=x.index (header t+1) := f.same _ (by omega) (by omega) (by omega)
  have shown := f.manifest a.banks.manifest
  have lay := f.layout a.layout
  exact ⟨⟨⟨f.tracks a.banks.tracked,shown,by rw [top];exact a.banks.room⟩,
    f.buffer a.layout a.buffer,a.old,f.res.trans a.empty,lay,reg,full⟩,
    ⟨⟨lay,shown.rank,by rw [top];exact b.high,b.even,b.legal⟩,
      h.loaded.stored.keep (fun _ l _=>f.same _ (by omega) (by omega) (by omega)),
      h.loaded.stock⟩,h.meter,h.matrix⟩

theorem Form.selected (p : Form t u A J x ps) (hm : 0<u.m) (le : u.m≤u.n)
    (f : PortRoster.Frame t u x y) : Form t u A J y ps := by
  have bot := PortRoster.bounds t u
  obtain ⟨a,b,c⟩ := space t u hm le
  have l : positions t u=queueBase t u+2*physical u.n := rfl
  have dim : physical u.n=64*u.n := rfl
  have hi := p.start
  have keep (i : Nat) (h : PortGauge.Reroll.control t u.n≤i) : y.index i=x.index i :=
    f.same i (by omega) (by omega) (by omega)
  refine ⟨?_,p.start,p.stop,p.control.keep (fun k r _=>keep k r),
    p.raw.keep (fun _ l=>keep _ (by omega)),(keep _ (by omega)).trans p.sentinel⟩
  rw [f.same _ (by omega) (by omega) (by omega)]
  exact p.bound

def paintWalk (t : Table) :=
  PortRoster.Picks.load t ;;ₚ PortRoster.sweep t (.project true)

theorem paintWalkRun (ok : h.Contact sc u) (input : Prepared t u q₀ S v s x r₀ q pool e)
    (desk : q.desk=h.front.desk) (perm : L.Perm (h.board.X++h.board.Y))
    (data : Block x.index (queueBase t u) L) (len : x.index 22=L.length) :
    ∃ y, Runs sc u (paintWalk t) x y
      (PortRoster.Picks.cost (physical u.n) L.length+PortRoster.fee (physical u.n)) ∧
      PortRoster.Frame t u x y ∧ Prepared t u q₀ S v s y (PortRoster.Picks.selected r₀ L) q pool e ∧
      PortBitmap.Marked (physical u.n) (queueBase t u) h.board.X h.board.Y (tape y) ∧
      PeelArray.bound (physical u.n) (h.board.X++h.board.Y) := by
  obtain ⟨r,c⟩ := member ok
  rw [←desk] at r c
  have nd := perm.nodup_iff.mpr ok.exact.2.2.2.1
  have eq : PeelArray.bound (physical u.n) (h.board.X++h.board.Y) :=
    fun _ l=>input.loaded.stock.high _ (List.mem_append.mpr ((List.mem_append.mp l).imp (fun w=>r w) (fun w=>c w)))
  have a := input.resident
  obtain ⟨w,p,f,g,d,k⟩ := PortRoster.Picks.path sc a.layout a.data a.all r c perm nd data len
    (fun _ l=>eq _ (perm.subset l))
  obtain ⟨y,b,j,reg,out⟩ := PortRoster.projectRun sc (f.frame.layout a.layout) g k
  have frame := f.frame.trans j
  exact ⟨y,p.seq b,frame,Frame.loaded frame input reg d,out,eq⟩

#print axioms Frame.loaded
#print axioms paintWalkRun
end Seed
end PortTwin
