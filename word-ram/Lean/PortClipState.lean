import PortClipUse
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Transport an actual rank receipt through the phase session, keeping
the search chart, all tags, address links, and the remaining paired queue.
The book counts the *real* rotation returned by the dispatcher. -/
namespace PortClip
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortRoster.Stem (encode mark)
open PortRosterFuse (Staged clip)
open PortClipVacant (Pair Zero)
open ForestLine (Touch)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (demand)
open PortFreshBank (Loaded Session Meter)
open PortRawPath (Resident)
open PortWalkPath (Prepared)
open PortLedger (Record)
open TensorBlocks (Table)
open ForestLine.Executable (Frontline Desk Shelf Clip Cutout)
open BoardCalendar (Log History)
open FiveStore (Store eval)
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n : Nat} {R C xs ys : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ z₁ : Record} {q b : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f g : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels}

open StencilStartup (directory)
open StencilPort (header)
open ParityPriceDigits (count)
open PortPivotBook (held)
open PortRankLedger (Added)
open FiveBound (width)

def append (v : PortPrefix.Book F P) (o : FiveStore.Op F) (j : Nat) :=
  {v with log := {v.log with edits := v.log.edits++[o]},resets := v.resets+j}

variable {o : FiveStore.Op F} {s₂ : Store F} {c : Clip}

omit [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem receipt (old : held n v s) (tick : FiveStoreBudget.tick (width n) s o=some (s₂,j)) :
    Added n v (append v o j) s o ∧ held n (append v o j) s₂ := by
  have a : Added n v (append v o j) s o := ⟨rfl,rfl,old⟩
  exact ⟨a,a.result tick⟩

omit [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem resident (h : Resident t u d S R C v s x r)
    (out : Returned t u s₂ x y)
    (tick : FiveStoreBudget.tick (width u.n) s o=some (s₂,j)) :
    Resident t u d S R C (append v o j) s₂ y r := by
  have p := out.frame
  have hi := h.layout.room
  have m : x.index (header t+1)≤y.index (header t+1) := p.base
  have ar : directory t u.n+physical u.n*9+2=archive t u.n := (PortScanArena.below t u).2.2.1
  have a : flags t u.n=archive t u.n+6 := rfl
  have f : flags t u.n+count u=queueBase t u := rfl
  have b : positions t u=queueBase t u+2*(64*u.n) := rfl
  have e : extent t u=positions t u+count u := rfl
  have same (i : Nat) (l : archive t u.n≤i) (k : i<extent t u+64*u.n) :
      y.index i=x.index i :=
    p.free _ (by omega) (Nat.lt_of_lt_of_le k hi)
  have man := h.banks.manifest.move (y:=y) (fun i l m=>same i l (by omega))
  have tr := h.banks.tracked.move (y:=y)
    (fun i g=>same _ (by omega) (by omega)) (fun i g=>same _ (by omega) (by omega))
  exact ⟨⟨tr,man,by omega⟩,out.buffer,(receipt h.old tick).2,out.result.trans h.empty,
    ⟨out.buffer.live.dim,man.pairs,h.layout.small,by omega⟩,
    fun i g=>(same _ (by omega) (by omega)).trans (h.data i g),h.all⟩

omit [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem patched (h : Staged t u d S v s x r q ys z₁ sc A rs E f)
    (out : Returned t u s₂ x y)
    (tick : FiveStoreBudget.tick (width u.n) s o=some (s₂,j)) :
    Staged t u d S (append v o j) s₂ y r q ys z₁ sc A rs E f :=
  ⟨resident h.resident out tick,h.session.desk,h.session.armed,
    h.session.ready.relinked out.frame out.buffer.live.dim,
    h.session.meter,h.session.cover,h.session.reverse⟩

#print axioms receipt
#print axioms resident
#print axioms patched
end PortClip
