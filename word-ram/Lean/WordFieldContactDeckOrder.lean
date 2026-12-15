import WordFieldContactCardRead
import WordGaugeArchiveChain
import WordGaugeBitmapFresh

namespace WordRAM.FieldCPU.ContactSeed.CardWords
open Lean.Grind ParityCode
open PortChart.Exit
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRAM.Native.Low32.Flat (baseBook fromCut)
open WordRAM.Native.Low32.Chrono.Tint.Alumni (src baseRow born)
open WordRAM.Native.Low32.Chrono.Tint.Archive (tail count whole succTail)
set_option maxHeartbeats 900000
set_option maxRecDepth 8500
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {j : Nat}

theorem exactDeck (c : Cursor sc u) : tail c (count c)=(src c).board.old++(src c).board.new := by
  rw [whole]
  change ((src c).board.old++(src c).board.new).reverse.reverse=_
  exact List.reverse_reverse _

theorem total (c : Cursor sc u) : count c=(src c).board.old.length+(src c).board.new.length := by
  change ((src c).board.old++(src c).board.new).reverse.length=_
  simp [Nat.add_comm]

theorem tailSize (c : Cursor sc u) (j : Nat) : (tail c j).length=j := by
  simp [tail]

theorem nextSlot (c : Cursor sc u) (k : Nat) (hj:j<k) :
    (tail c k)[(k-j-1)]'(by rw [tailSize];omega)=fromCut c j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e:j=k
    · subst j
      simp [succTail]
    have hh:j<k := by omega
    have i:k+1-j-1=k-j-1+1 := by omega
    have tt : (tail c (k+1))[k+1-j-1]'(by rw [tailSize];omega)=
        (fromCut c k :: tail c k)[k-j-1+1]'(by simp [tailSize];omega) :=
      getElem_congr (succTail (c:=c) (j:=k)) i (by rw [tailSize];omega)
    rw [tt]
    exact ih hh

theorem freshPosition (hj : j<count c) : baseRow c j ≠ 0 ↔ j<(src c).board.new.length := by
  rw [born hj]
  have name := nextSlot c (count c) hj
  have deck := exactDeck c
  have shape := total c
  have contact := (WordRelative.Source.cycle c).1.restart
  have idx := Compact.Indexed.station contact.present.base contact.present.even
  have nd : ((src c).board.old++(src c).board.new).Nodup := by
    have s:=idx.keys
    change (((src c).board.old++(src c).board.new).reverse).Nodup at s
    exact List.nodup_reverse.mp s
  change fromCut c j∈(src c).board.new ↔ _
  rw [←name]
  let i := count c-j-1
  have hi : i<((src c).board.old++(src c).board.new).length := by
    simp only [List.length_append]
    unfold i
    omega
  have ord : (tail c (count c))[i]'(by rw [tailSize];unfold i;omega)=
      ((src c).board.old++(src c).board.new)[i]'hi := by
    exact getElem_congr deck rfl (by rw [tailSize];unfold i;omega)
  rw [ord]
  by_cases l:i<(src c).board.old.length
  · rw [List.getElem_append_left l]
    have hm:((src c).board.old)[i]∈(src c).board.old:=List.getElem_mem l
    have hk := (List.nodup_append.mp nd).2.2
    have no : ¬((src c).board.old)[i]∈(src c).board.new := fun a=> hk _ hm _ a rfl
    exact ⟨fun v=>False.elim (no v),fun v=>False.elim (by unfold i at l;omega)⟩
  rw [List.getElem_append_right (Nat.le_of_not_gt l)]
  constructor
  · intro _
    unfold i at l
    omega
  intro _
  exact List.getElem_mem _

#print axioms freshPosition
end WordRAM.FieldCPU.ContactSeed.CardWords
