import PortForestRetirement
import PortPulseJournal
import PortCueCursor

/-! Fill a genuine pending external scan with one top-cut retirement.
The scan count and already-spent indices do not change. The validity
proof uses the old key's identity, not a new birth or a look-ahead
assumption about the next event. -/
namespace PortLedger
open Lean.Grind FiveRoundsLedger FiveScanOuter
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4300000
set_option maxRecDepth 6500

variable {d : Record} {g k : Nat} {prior : PortPulse.Calls}

def cutDrop (k : Nat) : Outside := ⟨.idle,[k],[],[]⟩
def fillDrop (d : Record) (prior : PortPulse.Calls) (k : Nat) : Record :=
  {d with last:=FamilyDrop d.last k,out:=prior++[cutDrop k]}

theorem capChain (h : Chain (Gap Outside.create Outside.after) (prior++[PortPulse.pause])) :
    Chain (Gap Outside.create Outside.after) (prior++[cutDrop k]) := by
  induction prior with
  | nil => exact True.intro
  | cons x xs ih =>
    cases xs with
    | nil => exact h
    | cons y ys => exact ⟨h.1,ih h.2⟩

theorem fillMap {A : Type} (fn : Outside→List A)
    (head : d.out=prior++[PortPulse.pause]) (eq : fn (cutDrop k)=fn PortPulse.pause) :
    (fillDrop d prior k).out.flatMap fn=d.out.flatMap fn := by
  change (prior++[cutDrop k]).flatMap fn=d.out.flatMap fn
  rw [head]
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,eq]

theorem fillNames (head : d.out=prior++[PortPulse.pause]) :
    names g (fillDrop d prior k) = names g d := by
  simp only [names,created,fillDrop,head,List.flatMap_append]
  rfl

theorem fillValid (old : Valid g d) (head : d.out=prior++[PortPulse.pause])
    (top : k∉below d.last) (ancestor : k∈cuts d.start)
    (notYet : k∉d.out.flatMap Outside.drops)
    (fresh : k∉d.out.flatMap Outside.create)
    (noParent : k∉d.inside.map Local.parent) :
    Valid g (fillDrop d prior k) := by
  let e := fillDrop d prior k
  have creates : e.out.flatMap Outside.create=d.out.flatMap Outside.create := fillMap _ head rfl
  have links : e.out.flatMap Outside.sons=d.out.flatMap Outside.sons := fillMap _ head rfl
  have seen : e.out.flatMap Outside.discovered=d.out.flatMap Outside.discovered := fillMap _ head rfl
  have up : e.out.flatMap Outside.promoted=d.out.flatMap Outside.promoted := fillMap _ head rfl
  have tail : e.out.flatMap Outside.drops=d.out.flatMap Outside.drops++[k] := by
    rw [head]
    change (prior++[cutDrop k]).flatMap Outside.drops=(prior++[PortPulse.pause]).flatMap Outside.drops++[k]
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,cutDrop,PortPulse.pause]
  have pool : e.pool=d.pool := by
    unfold Record.pool
    change d.original++cuts d.start++e.out.flatMap Outside.create=d.pool
    rw [creates]
    rfl
  refine ⟨old.initial,old.final.dropTop top,old.lines,?_,?_,?_,?_,?_,?_,?_,
    old.localProgress,old.firstUnits,old.consumed,old.unary⟩
  · rw [creates]
    exact ⟨old.survives.1,fun i m=>keepsOld (old.survives.2 m) (fun eq=>fresh (eq ▸ m))⟩
  · rw [tail]
    exact ⟨PortSnoc.snocDistinct old.old.1 notYet,
      List.append_subset.mpr ⟨old.old.2,by simpa⟩⟩
  · rw [links,pool];exact old.once
  · rw [seen,pool];exact old.discovered
  · rw [up,pool];exact old.promoted
  · exact capChain (head ▸ old.linked)
  exact ⟨old.parents.1,fun i m=>keepsOld (old.parents.2 m) (fun eq=>noParent (eq ▸ m))⟩

#print axioms fillValid
end PortLedger
