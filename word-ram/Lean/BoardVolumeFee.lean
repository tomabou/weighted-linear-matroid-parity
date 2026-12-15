import BoardVolumeCount
/-! The signed height of *every* admissible open vertex in a fixed
paired support is determined by the support itself. This does not use
uniqueness of a tight matching or any genericity of the field. -/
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

def included (w : Books P) (k : Nat) (L : List Nat) (j : Nat) :=
  decide ((w.link j).1∈w.stalk k::L)

include p h mk d
theorem floor :
    floorCost w.sets w.q w.cs L = price w.q (w.cs.filter (included w k L)) +
      depth w.sets w.q w.cs (w.stalk k) := by
  suffices ∀ K:List Nat,K⊆w.cs→floorCost w.sets w.q K L =
      price w.q (K.filter (included w k L)) + depth w.sets w.q K (w.stalk k)
    from this _ (fun _ h=>h)
  intro K
  induction K with
  | nil => intro _;simp [price,floorCost,depth];grind
  | cons j K ih =>
    intro inc
    have mj := inc List.mem_cons_self
    rw [floorCost,depth,ih (fun _ m=>inc (List.mem_cons_of_mem _ m)),p.count h mk d mj]
    cases e : w.sets j (w.stalk k) with
    | true =>
      have no := p.anc mk d mj e
      simp only [included,List.filter_cons,no,decide_false,Bool.false_eq_true,
        ↓reduceIte,Bool.toNat_true,Nat.zero_add,copies]
      grind
    | false =>
      by_cases mh : (w.link j).1∈Y <;>
        simp only [included,List.filter_cons,mh,decide_false,decide_true,Bool.false_eq_true,
          ↓reduceIte,Bool.toNat_false,Nat.add_zero,copies,price,List.map_cons,List.sum_cons] <;>
        grind

theorem noextra (mi : i∈L) : extra w.sets w.q i L w.cs=0 := by
  suffices ∀ K:List Nat,K⊆w.cs→extra w.sets w.q i L K=0 from this _ (fun _ e=>e)
  intro K
  induction K with
  | nil => intro _;rfl
  | cons j K ih =>
    intro inc
    have no : ¬(w.sets j i=true ∧ pop (w.sets j) L%2=0) := by
      rintro ⟨yes,bad⟩
      have one := p.odd h mk d (inc List.mem_cons_self) mi yes
      omega
    rw [extra,ite_eq_right no,ih (fun _ m=>inc (List.mem_cons_of_mem _ m))]
    grind

variable [Std.IsLinearOrder P]
omit h mk d in
theorem matchErase (pair : Match (w.wires s.desk) (holes L i) m) :
    Match (w.wires s.desk) (fun x=>x∈L.erase i) m := by
  have eq : (fun x=>x∈L.erase i)=holes L i := by
    funext x
    exact propext ((List.nodup_cons.mp p.nd).2.mem_erase_iff.trans and_comm)
  rw [eq]
  exact pair

theorem fee (mi : i∈L) (pair : Match (w.wires s.desk) (holes L i) m) :
    H w i = gap w.sets w.cs w.p w.q L := by
  have balance : price w.p (L.erase i) = floorCost w.sets w.q w.cs (L.erase i) :=
    ParityShieldPrice.graph h.escrow.support ((List.nodup_cons.mp p.nd).2.erase i)
      (p.matchErase pair)
  have bill := ParityProgressWitness.remove w.sets w.cs w.p w.q
    (List.perm_cons_erase mi).symm
  rw [p.noextra h mk d mi] at bill
  unfold H
  unfold gap at *
  grind

theorem sameHeight {n : Nat→Nat} (mi : i∈L) (mj : j∈L)
    (a : Match (w.wires s.desk) (holes L i) m)
    (b : Match (w.wires s.desk) (holes L j) n) : H w i=H w j :=
  (p.fee h mk d mi a).trans (p.fee h mk d mj b).symm

#print axioms sameHeight
end Slice
end PortChart.Exit
