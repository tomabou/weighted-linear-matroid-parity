import PortSeedRawTwin
import PortCopyInput
import BitmapOrder
import PortPeelPlan
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Capacity and donor proofs for arbitrary physical orderings of
the two walk sides. In particular these need not be shelf order. -/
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

structure Found (N : Nat) (s : Store F) (h : Harvest F P) (R C : List Nat) (xs : Pairs)
    (probes : Nat) : Prop where
  nodup : (R++C).Nodup
  supported : ParityNonzero.Only (eval s) R C h.board.matching
  limit : ∀i∈R++C,i<N
  result : PortForcedMatch.solve (eval s) R C=some (xs,probes)
  selection : Chosen (h.board.tags h.board.matching) h.board.matching h.board.newGates xs
  bounded : ∀e∈xs,e.1<N ∧ e.2<N
  order : (flat xs).Perm (h.board.X++h.board.Y)
  size : xs.length=R.length
  slots : 5*R.length+1≤2*N

theorem find (ok : h.Contact sc u) (sched : Schedule (lines u.m u.n) (physical u.n) v.log)
    (prior : Prepared t u q₀ S v s x r₀ q pool sched.record) (desk : q.desk=h.front.desk)
    (rows : R.Perm h.board.X) (cols : C.Perm h.board.Y) :
    ∃xs probes, Found (physical u.n) s h R C xs probes := by
  have mat := prior.matrix
  have high := prior.loaded.stock.high
  have count := prior.meter.limit prior.loaded.stock
  rw [desk] at mat high count
  obtain ⟨hm,le⟩ := prior.loaded.space.legal
  have sub : h.walk⊆h.front.desk.shelf.axes := by
    have cut := ok.phase.base.escrow.transaction ok.phase.base.armed.ready.live ok.cards.openEdges
      ok.cards.ports ok.collision ok.distinct
    intro i m
    rcases List.mem_append.mp (cut.listed.subset m) with l|r
    · exact List.mem_append_left _ (h.front.desk.shelf.rowSub h.walk l)
    exact List.mem_append_right _ (h.front.desk.shelf.colSub h.walk r)
  have order := rows.append cols
  have nodup := order.nodup_iff.mpr ok.exact.2.2.2.1
  have inside : (R++C)⊆h.front.desk.shelf.axes :=
    order.subset.trans (ok.exact.2.2.1.symm.subset.trans sub)
  have limit : ∀i∈R++C,i<physical u.n := fun i m=>high _ (inside m)
  have support := PortBitmap.preserve rows cols (onOld ok (s:=s) mat)
  obtain ⟨ys,c,result,arr,_⟩ := PortForcedMatch.exact nodup support
  obtain ⟨perm,bounded⟩ := restoredOld nodup support limit arr
  have chosen := allSelected ok (arr.trans (rows.map (fun i=>(i,h.board.matching i))))
  have len : ys.length=R.length := by simpa using arr.length_eq
  have r := perm.length_eq
  rw [sizeFlat,len] at r
  have size := PortLedger.placed (xs:=R++C) (ys:=h.front.desk.shelf.axes) ⟨nodup,inside⟩
  have small : 2*R.length≤PortLedger.names (lines u.m u.n) sched.record := by omega
  have slots := (PortPeelPlan.capacity (v:=v) hm le sched small).1
  exact ⟨ys,c,nodup,support,limit,result,chosen,bounded,perm.trans order,len,slots⟩

theorem peelFrame (p : Form t u A J x ps) (hm : 0<u.m) (le : u.m≤u.n)
    (g : PortPeelABI.Guard t (physical u.n) (directory t u.n) (queueBase t u) (tape x) Y) (pc : Nat) :
    PortCopyFrame.Frame t u x (pack x Y pc) := by
  have top := (space t u hm le).2.2
  have hi := p.start
  have lim := p.bound
  have e := p.stop
  have lower : StencilPivotCursor.key (directory t u.n) (physical u.n)+2=archive t u.n :=
    bottom t u.n
  refine ⟨g.base,?_,rfl⟩
  intro i l a b
  exact g.fixed i (by omega) (Nat.lt_of_lt_of_le (show i<A by omega) lim) b

theorem Raw.strip (r : Raw t u y L) (ord : L.Perm (h.board.X++h.board.Y))
    (hm : 0<u.m) (le : u.m≤u.n) (start : control t u.n+14≤J) :
    PortCopyWalk.Strip t u y L (scratch t u) J h :=
  ⟨ord,r.block,r.stop,r.start,Nat.add_le_add_left r.short _,
    Nat.le_trans (space t u hm le).2.1 (space t u hm le).2.2,by omega⟩

#print axioms find
#print axioms peelFrame
#print axioms Raw.strip
end Seed
end PortTwin
