import PortEpochAperture
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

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

open PortGauge.Trim (ptrs)
variable {D : Nat}

theorem findEpoch (ok : h.Contact sc u) (bound : PortCopyWalk.Aperture u h)
    (prior : Prepared t u q₀ S v s x r₀ q pool e) (desk : q.desk=h.front.desk)
    (rows : R.Perm h.board.X) (cols : C.Perm h.board.Y) :
    ∃xs probes, Found (physical u.n) s h R C xs probes := by
  have mat := prior.matrix
  have high := prior.loaded.stock.high
  rw [desk] at mat high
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
  have slots := bound.old
  rw [←rows.length_eq] at slots
  exact ⟨ys,c,nodup,support,limit,result,chosen,bounded,perm.trans order,len,slots⟩

theorem segmentEpoch (ok : h.Contact sc u) (bound : PortCopyWalk.Aperture u h)
    (prior : Prepared t u q₀ S v s x r₀ q pool e) (desk : q.desk=h.front.desk)
    (form : Form t u A J x h.board.newGates) (free : Vacant (eval s) h.board.newGates)
    (rows : R.Perm h.board.X) (cols : C.Perm h.board.Y) (data : Arrays t u x R C)
    (pins : ptrs x (physical u.n) J D h.board.new)
    (p back : Program) :
    ∃ y j, Segment (ParityCode.code (p++(leadingPass t).emit p.length++back) sc u)
      (jump x p.length) (jump y (p.length+(leadingPass t).size)) j ∧
      j≤fee t u.n h.board.X.length h.board.newGates.length ∧ Arrival t u s A J x y h ∧
      ptrs y (physical u.n) J D h.board.new := by
  obtain ⟨xs,k,f⟩ := findEpoch ok bound prior desk rows cols
  let pc := p.length+PortPeelLead.size t
  let tail := (command t).emit pc ++ back
  obtain ⟨Y,i,old,e,out⟩ := PortPeelLead.segment sc u x p tail prior.resident.buffer
    (PortDispatch.capacity u.n) data f.slots f.nodup f.supported f.limit f.result
  obtain ⟨hm,le⟩ := prior.loaded.space.legal
  obtain ⟨y,r,a⟩ := enterPins sc hm le form f out pc free pins
  obtain ⟨j,g,next⟩ := r (p++PortPeelLead.code t p.length) back
  rw [List.length_append,PortPeelLead.length] at next
  simp only [leadingPass,peel,seq,pc,tail,List.append_assoc,Nat.add_assoc] at old next ⊢
  refine ⟨y,i+j,QuadDetCompiler.join old next,?_,a⟩
  unfold fee
  rw [←rows.length_eq]
  exact Nat.add_le_add e g

#print axioms segmentEpoch
end Seed
end PortTwin

