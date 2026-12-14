import PortRefreshTariff
/-! Restore the real dimension after the four actual sorted receiver
indexes are built. No old heap, owner or cap word obtains a new meaning. -/
namespace PortRefresh
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortScanArena (Arena Protected mark)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending awakening)
open BoardCalendar (Log History)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive wakeAt)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n R : Nat} {xs : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}
open PortChart.Exit.Sweeper (Within Plays Cue deck order sweep Complete Present Realized doneOnce)
open PortChart.Exit.Sweeper.Driver (price program)
open PortChart.Replay (Untouched)
open PortClip (Owners Tags)
variable {ds es : List Cue} {postS : Store F}
open PortLaunch.Records (ptr Item)
open PortClockShift (code)
open PortScanTariff (packet)
open ParityPrice (Lex)
open PortRecordStart (Sources Payload Banks)
open PortRecordBank (Trees labels)
open PortRole (Words bank bits)
variable {a : Desk F P} {cap : Option (Lex P)} {trees : Trees}
open PortRecordBank (Actual Fixed point top strip cell)
open PortRecordStart (Issued)

variable {p b : Nat} {D : FiveScan.Task Nat Nat (Lex P) F} {r₁ s₁ : Bool} {tree : FiveScanIndex.Tree Nat Nat}

theorem actualCopy (h : Actual x n b p D r₁ s₁ tree)
    (keep : ∀ i,100≤i → y.index i=x.index i) (val : y.value=x.value) :
    Actual y n b p D r₁ s₁ tree := by
  have lo := h.low
  have min : b≤strip b n := Nat.le_add_right _ _
  have len := h.size
  obtain ⟨low,hi⟩ := h.room
  refine ⟨⟨⟨lo,h.small,h.room,?_,?_,?_,?_,?_,h.perm,?_,?_,h.good,h.height⟩,?_⟩,h.exactOrder⟩
  · rw [keep _ (by omega),keep _ (by omega),h.ptr]
  · rw [keep _ (by omega),h.base]
  · rw [keep _ (by omega),h.length]
  · rw [keep _ (by omega),h.address]
  · exact h.data.copy (fun _ _ _=>keep _ (by omega))
  · simpa only [PortDeadlineMerge.key,val] using! h.ordered
  · rw [keep _ (by omega)]
    exact h.live.transport (fun _ m _=>keep _ m)
  simpa only [PortRecordStable.Ties,PortDeadlineMerge.key,val] using! h.ties

theorem issuedCopy (h : Issued x b D)
    (keep : ∀ i,27≤i → y.index i=x.index i) : Issued y b D := by
  have lo := h.low
  have mid := h.mid
  have link := h.link
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [keep _ (by decide)];exact lo
  · rw [keep _ (by decide)];exact h.high
  · rw [keep _ (by decide)];exact h.rows.copy (fun _ _ _=>keep _ (by omega))
  · rw [keep _ (by decide)];exact h.cols.copy (fun _ _ _=>keep _ (by omega))
  · rw [keep _ (by decide)];exact h.data.copy (fun _ _ _=>keep _ (by omega))
  · rw [keep _ (by decide),keep _ (by decide)];exact link
  · rw [keep _ (by decide),keep _ (by decide)];exact mid
  · rw [keep _ (by decide),keep _ (by decide)];exact h.stop
  rw [keep _ (by decide),keep _ (by decide)];exact h.count

def reset := block [.mov 1 35]

theorem finish (h : Banks x (8*u.n) (heap (physical u.n) R) (queueBase t u)
    (task u.n a cap) trees) (dim : x.index 35=physical u.n)
    (left : x.index 27=queue (physical u.n) R) (right : x.index 30≤queue (physical u.n) R+4*physical u.n)
    (safe : ∀ i j,PortIndexFootprint.Safe (fence (physical u.n) R)
      (tail u.n R i j-4) (PortRecordBank.tag (queueBase t u) (task u.n a cap))
      x.index (trees i j) (x.index (tail u.n R i j-1))) :
    Filled t u R (setI x 1 (x.index 35)) a cap trees := by
  let y := setI x 1 (x.index 35)
  have keep (i) (m : 27≤i) : y.index i=x.index i := set_ne _ _ (by omega)
  refine ⟨⟨h.pointer,h.high,issuedCopy h.send keep,⟨h.words.small,?_⟩,
    fun i j=>actualCopy (h.bank i j) (fun _ hi=>keep _ (by omega)) rfl⟩,left,right,dim,?_⟩
  · intro i mi
    have lo := (h.words.small i mi).1
    change Item y _ _ _ _
    unfold Item
    rw [keep _ (by omega),keep _ (by omega)]
    exact h.words.read i mi
  intro i j
  have k := h.bank i j
  have b := k.low
  have min : head u.n R i j≤strip (head u.n R i j) (8*u.n) := Nat.le_add_right _ _
  have room := k.room
  change 100≤head u.n R i j at b
  change _≤_ ∧ _+4<tail u.n R i j at room
  change PortIndexFootprint.Safe _ _ _ y.index _ (y.index _)
  have high : 27≤tail u.n R i j-1 := by
    unfold tail head PortRecordBank.top
    unfold head at b
    omega
  rw [keep _ high]
  exact (safe i j).same (fun _ l _=>keep _ (by omega))

#print axioms actualCopy
#print axioms issuedCopy
#print axioms finish

end PortRefresh
