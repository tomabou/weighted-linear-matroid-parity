import PortSeedMarks
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Recover the sorted arrays from a raw alternating walk on the live
chart. Selection bits are explicitly cleared before reuse. -/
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

def classify (t : Table) :=
  paintWalk t ;;ₚ lift (PortBitmapCompact.cmd t)
def selectFee (N l : Nat) :=
  PortRoster.Picks.cost N l+PortRoster.fee N+PortBitmapCompact.fee N

theorem selectBound (hn : 0<n) (l : Nat) :
    selectFee (physical n) (2*l) ≤ 427*((l+1)*physical n) := by
  have wide : 64≤physical n := by unfold physical;omega
  have high := Nat.mul_le_mul_left l wide
  unfold selectFee PortRoster.Picks.cost PortRoster.Picks.tariff PortRoster.fee PortBitmapCompact.fee
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm l 128 (physical n)]
  omega

structure Classified (t : Table) (u : Input F P) (q₀ : Bid) (S : Labels) (v : Book F P)
    (s : Store F) (x y : Ctrl F P) (r : Roster) (q : Log F P) (pool : List Nat) (e : Record)
    (A J : Nat) (h : Harvest F P) : Prop where
  input : Prepared t u q₀ S v s y r q pool e
  form : Form t u A J y h.board.newGates
  rows : (order (physical u.n) h.board.X).Perm h.board.X
  cols : (order (physical u.n) h.board.Y).Perm h.board.Y
  arrays : Arrays t u y (order (physical u.n) h.board.X) (order (physical u.n) h.board.Y)
  upper : ∀i,extent t u+physical u.n≤i → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem classifyRun (ok : h.Contact sc u)
    (input : Prepared t u q₀ S v s x r₀ q pool e) (desk : q.desk=h.front.desk)
    (form : Form t u A J x h.board.newGates)
    (perm : L.Perm (h.board.X++h.board.Y))
    (data : Block x.index (queueBase t u) L) (len : x.index 22=L.length) :
    ∃ y, Runs sc u (classify t) x y (selectFee (physical u.n) L.length) ∧
      Classified t u q₀ S v s x y (PortRoster.Picks.selected r₀ L) q pool e A J h := by
  obtain ⟨z,b,f,w,marked,small⟩ := paintWalkRun ok input desk perm data len
  obtain ⟨hm,le⟩ := input.loaded.space.legal
  have room := form.selected hm le f
  have l := w.resident.layout
  have bot : StencilPivotCursor.key (directory t u.n) (physical u.n)+2=archive t u.n := bottom t u.n
  have pos : queueBase t u=StencilPivotCursor.key (directory t u.n) (physical u.n)+8+count u := by
    unfold queueBase PortChart.flags;omega
  have countAt : (tape z).ix (StencilPivotCursor.key (directory t u.n) (physical u.n)+3)=count u := by
    rw [show (3:Nat)=2+1 by rfl,←Nat.add_assoc,bot];exact l.pairs
  have enough : queueBase t u+2*physical u.n≤(tape z).ix (header t+1) :=
    Nat.le_trans (Nat.le_add_right _ _) w.resident.banks.room
  obtain ⟨Y,r,o⟩ := PortBitmapCompact.run w.resident.buffer countAt l.small pos enough marked
  have run := liftRun sc u r
  have base := (PortRoster.regions t u).labels
  have low := PortRoster.bounds t u
  have width : queueBase t u+2*physical u.n=positions t u := rfl
  have size : physical u.n=64*u.n := rfl
  have frame := peelFrame room hm le o.guard z.pc
  have pair := PortBitmap.pair ok.exact.2.2.2.1 small
  exact ⟨_,b.seq run,frame.move w o.buffer,room.peeled hm le o.guard z.pc,pair.1,pair.2,
    o.input,fun i a=>(o.fixed _ (by omega) (by omega)).trans (f.same _ (by omega)
      (by omega) (by omega)),o.mem.trans f.field,f.val,f.res⟩

theorem walkLen (ok : h.Contact sc u) (perm : L.Perm (h.board.X++h.board.Y)) :
    L.length=2*h.board.X.length := by
  have a := (PortForcedMatch.begin ok.exact.2.2.2.1 ok.annotation.only).paired.length_eq
  rw [List.length_map] at a
  rw [perm.length_eq,List.length_append];omega

#print axioms classifyRun
#print axioms walkLen
#print axioms selectBound
end Seed
end PortTwin
