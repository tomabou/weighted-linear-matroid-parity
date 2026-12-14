import BoardVolumeFee
/-! Eliminate all nested dummy payments before decoding any real
witness. In particular the strict ancestor offset is charged exactly
twice, not only on the input or only on the output end. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable PortPivot
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] [LE P]
  {sc : Scalars P} {u : Input F P} {s z : Frontline F P} {w : Books P}
  {i j k t b r x y : Nat} {L : List Nat} {routes : Nat→List Nat}
  {storage : Nat→Nat→List Nat}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

open ParityLayout ParityConnectGate ParityPeelPass ParityBRUnique ParityBR
  ParityOptimal ParityShieldTerm ParityShieldDet ParityShieldPort ParityProgressWitness
open Reopen (H tip)
open Reopen.Gauge (start ancestorPay Docket)
variable [DecidableEq F] [DecidableLE P] {m : Nat→Nat} {K : List Nat}

open ParityProgressShape (gap)
namespace Slice
variable (p : Slice u s w k L) (h : Station sc u s w)
  (mk : k∈w.cs) (d : Docket w)
local notation "Y" => (w.stalk k::L)

def reals (u : Input F P) (w : Books P) (k : Nat) (L : List Nat) :=
  (ends (graph u)).filter (fun x=>decide (x∈w.stalk k::L))

include p h mk
theorem paired :
    (Y).Perm (reals u w k L ++ ends ((w.cs.filter (included w k L)).map w.link)) := by
  let f := fun x=>decide (x∈Y)
  have all : (Y).Perm (s.desk.shelf.axes.filter f) := by
    apply ParityInitBest.rearrange p.nd (h.armed.ready.table.sparse.1.filter _)
    intro x
    simp only [List.mem_filter,f,decide_eq_true_eq]
    exact ⟨fun m=>⟨p.allAxes h mk m,m⟩,And.right⟩
  have dummy : (ends w.ds).filter f=ends ((w.cs.filter (included w k L)).map w.link) := by
    suffices ∀K:List Nat,K⊆w.cs→
        (ends (K.map w.link)).filter f=ends ((K.filter (included w k L)).map w.link)
      from this _ (fun _ e=>e)
    intro K
    induction K with
    | nil => intro _;rfl
    | cons j K ih =>
      intro inc
      have both := (p.saved _ (inc List.mem_cons_self)).1
      have rec0 := ih (fun _ e=>inc (List.mem_cons_of_mem _ e))
      by_cases yes : (w.link j).1∈Y
      · simp only [List.map_cons,ends,List.filter_cons,f,included,decide_eq_true yes,
          decide_eq_true (both.mp yes),↓reduceIte];rw [rec0]
      · simpa only [List.map_cons,ends,List.filter_cons,f,included,decide_eq_false yes,
          decide_eq_false (mt both.mpr yes),Bool.false_eq_true,↓reduceIte] using rec0
  have perm := (h.armed.ready.table.part.append_right (ends w.ds)).trans h.escrow.layout.order.symm
  have ans := all.trans (perm.symm.filter f)
  rw [List.filter_append,dummy] at ans
  exact ans

include d
variable [Std.IsLinearOrder P]
theorem realFee (mi : i∈L) (pair : Match (w.wires s.desk) (holes L i) m) :
    H w i - Reopen.Gauge.start w k = price w.p (reals u w k L) := by
  have q := p.fee h mk d mi pair
  rw [gap,p.floor h mk d] at q
  have pr := price_perm w.p (p.paired h mk)
  rw [price_append,dummy_price _ w.q _ _ (fun _ mj=>h.escrow.due _ (List.mem_filter.mp mj).1)] at pr
  change w.p (w.stalk k) + price w.p L=_ at pr
  have t : Reopen.Gauge.start w k= -(w.p (w.stalk k)-depth w.sets w.q w.cs (w.stalk k)) -
      (depth w.sets w.q w.cs (w.stalk k)+depth w.sets w.q w.cs (w.stalk k)) := rfl
  rw [t]
  grind

#print axioms realFee
end Slice
end PortChart.Exit
