import PortRefreshSizing

/-! Preserve each bank on the exact bounded pre-clone footprint, with
arbitrary writes higher in memory and arbitrary low temporary changes. -/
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
open PortClip (Encounter Offered)
variable {ys : List Nat}
open PortSignedCap (Pack Placement BankSafe Advanced beforeContact contactTime)
open PortChart.Exit (Network Ports)
open RollKernel (Recipe)
open PortNativePC (beginAt)
open PortTracked (body)
open PortController (step)
open ParityGuard (Closed)
variable {slots : Nat→Nat} {e : Nat×Nat} {δ : Lex P} {K : Nat}
open PortRecordScale (Source)
open PortRecordArena (Zone)
open PortRecordStart (senders)
open PortBill (lines)
open PortRecordBank (Actual Fixed point top strip cell)
open PortRecordStart (Issued)

variable {p b : Nat} {D : FiveScan.Task Nat Nat (Lex P) F} {r₁ s₁ : Bool} {tree : FiveScanIndex.Tree Nat Nat}

theorem priorCopy (h : Actual x n b p D r₁ s₁ tree)
    (keep : ∀ i,100≤i → i<top b n → y.index i=x.index i) (val : y.value=x.value) :
    Actual y n b p D r₁ s₁ tree := by
  have lo := h.low
  have min : b≤strip b n := Nat.le_add_right _ _
  have len := h.size
  obtain ⟨low,hi⟩ := h.room
  refine ⟨⟨⟨lo,h.small,h.room,?_,?_,?_,?_,?_,h.perm,?_,?_,h.good,h.height⟩,?_⟩,h.exactOrder⟩
  · rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega),h.ptr]
  · rw [keep _ (by omega) (by omega),h.base]
  · rw [keep _ (by omega) (by omega),h.length]
  · rw [keep _ (by omega) (by omega),h.address]
  · exact h.data.copy (fun _ _ _=>keep _ (by omega) (by omega))
  · simpa only [PortDeadlineMerge.key,val] using! h.ordered
  · rw [keep _ (by omega) (by omega)]
    exact h.live.transport (fun _ m k=>keep _ m (by omega))
  simpa only [PortRecordStable.Ties,PortDeadlineMerge.key,val] using! h.ties

theorem senderCopy (h : Issued x b D)
    (keep : ∀ i,27≤i → i≤30∨100≤i ∧ i<b → y.index i=x.index i) : Issued y b D := by
  have lo := h.low
  have hi := h.high
  have stop := h.stop
  have len := h.count
  have mid := h.mid
  have link := h.link
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [keep _ (by decide) (by omega)];exact lo
  · rw [keep _ (by decide) (by omega)];exact h.high
  · rw [keep _ (by decide) (by omega)];exact h.rows.copy (fun _ _ _=>keep _ (by omega) (by omega))
  · rw [keep _ (by decide) (by omega)];exact h.cols.copy (fun _ _ _=>keep _ (by omega) (by omega))
  · rw [keep _ (by decide) (by omega)];exact h.data.copy (fun _ _ _=>keep _ (by omega) (by omega))
  · rw [keep _ (by decide) (by omega),keep _ (by decide) (by omega)];exact link
  · rw [keep _ (by decide) (by omega),keep _ (by decide) (by omega)];exact mid
  · rw [keep _ (by decide) (by omega),keep _ (by decide) (by omega)];exact h.stop
  rw [keep _ (by decide) (by omega),keep _ (by decide) (by omega)];exact h.count


def cold (n R : Nat) := R+512*physical n
def clones (n R : Nat) := R+560*physical n

theorem endBound (n R : Nat) (r s : Bool) : tail n R r s≤cold n R := by
  cases r <;>cases s <;>simp [tail,head,PortRecordBank.start,top,heap,cold,physical] <;>omega

theorem Filled.copy (h : Filled t u R x a cap trees)
    (keep : ∀ i, i=23 ∨ (27≤i ∧ i≤30) ∨ i=97 ∨ (100≤i ∧ i<cold u.n R) → y.index i=x.index i)
    (dim : y.index 1=physical u.n) (val : y.value=x.value) :
    Filled t u R y a cap trees := by
  have lim : heap (physical u.n) R ≤ cold u.n R := by unfold heap cold;omega
  refine ⟨⟨(keep _ (by omega)).trans h.pointer,(keep _ (by omega)).trans h.high,
    senderCopy h.send (fun _ l k=>keep _ (by omega)),⟨h.words.small,?_⟩,?_⟩,
    (keep _ (by omega)).trans h.first,by rw [keep _ (by omega)];exact h.last,dim,?_⟩
  · intro i mi
    obtain ⟨lo,hi⟩ := h.words.small i mi
    unfold Item
    rw [keep _ (by omega),keep _ (by omega),val]
    exact h.words.read i mi
  · intro i j
    have cap := endBound u.n R i j
    exact priorCopy (h.bank i j) (fun j l z=>keep j (.inr (.inr (.inr ⟨l,Nat.lt_of_lt_of_le z cap⟩)))) val
  intro i j
  have k := h.bank i j
  have b := k.low
  have cap := endBound u.n R i j
  have min : head u.n R i j≤strip (head u.n R i j) (8*u.n) := Nat.le_add_right _ _
  have room := k.room
  change 100≤head u.n R i j at b
  change _≤_ ∧ _+4<tail u.n R i j at room
  unfold head at min b
  rw [keep _ (by omega)]
  exact (h.safe i j).same (fun _ l z=>keep _ (by omega))

#print axioms priorCopy
#print axioms senderCopy
#print axioms endBound
#print axioms Filled.copy

end PortRefresh
