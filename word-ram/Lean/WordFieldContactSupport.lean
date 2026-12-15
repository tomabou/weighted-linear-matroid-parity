import WordFieldContactPair
import WordGaugeDecoder
import PortChartContactCross

namespace WordField.ContactPair
open Lean.Grind ParityCode WordRAM
open PortChart.Exit (Harvest)
open WordRAM.Native.Low32.Chrono.Decode (Data)

set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F]
  [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {u : Input F P} {sc : Scalars P}
  {h : Harvest F P} {b top : Nat} {A : Mem b} {f : Nat→Nat} {S : FiveStore.Store F}

def inverse (A : Mem b) (physicalID : Nat) := (get A .gram 8 12 physicalID).toNat

theorem mapNodup (xs : List Nat) (nd : xs.Nodup)
    (inj : ∀i∈xs,∀j∈xs,f i=f j→i=j) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩:=List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    refine ⟨?_,ih b (fun _ mi _ mj=>inj _ (.tail _ mi) _ (.tail _ mj))⟩
    intro mx
    obtain ⟨j,mj,eq⟩:=List.mem_map.mp mx
    exact a ((inj _ (.tail _ mj) _ List.mem_cons_self eq) ▸ mj)

theorem actualSupport (h₀ : h.Contact sc u) (m : Model h.front f top S)
    (decode : ∀ i∈h.front.desk.shelf.axes,Data A h.front f i) (fit : top≤PortBill.physical u.n) :
    let R:=h.board.X.map f
    let C:=h.board.Y.map f
    (R++C).Nodup ∧ (∀i∈R++C,i<PortBill.physical u.n) ∧
    ParityNonzero.Only (FiveStore.eval S) R C (physicalMate f (inverse A) h.board.matching) := by
  intro R C
  have on : ∀ i∈h.board.X++h.board.Y,i∈h.front.desk.shelf.axes := h₀.onShelf
  have inv : ∀ i∈h.board.X++h.board.Y,inverse A (f i)=i := by
    intro i hi
    unfold inverse
    rw [(decode i (on i hi)).inv]
    rfl
  have nodup := h₀.exact.2.2.2.1
  have inj : ∀i∈h.board.X++h.board.Y,∀j∈h.board.X++h.board.Y,f i=f j→i=j := by
    intro i hi j hj e
    rw [←inv i hi,←inv j hj,e]
  have list : R++C=(h.board.X++h.board.Y).map f := (List.map_append ..).symm
  refine ⟨?_,?_,physical h₀.exact.2.2.2.2.2 inv ?_⟩
  · rw [list]
    exact mapNodup _ nodup inj
  · intro i mi
    rw [list] at mi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mi
    exact Nat.lt_of_lt_of_le (m.lt _ (on _ hj)) fit
  intro i hi j hj
  exact (m.eq i (on i (List.mem_append_left _ hi)) j (on j (List.mem_append_right _ hj))).symm

#print axioms actualSupport
end WordField.ContactPair
