import PortEpochOrdered
import PortLibraryRead
import PortChartContactRotate
import BoardVolumeRead

/-! Only at an actual cross-root contact: the just-current ledger
recovers each requested support from the price, even when its
archived order came from an older phase or a reversed contraction.
No page contents, matching or archive position is supplied at runtime. -/

namespace PortEpoch.Physical.Sparse
open Lean.Grind ParityCode ParityPrice ParityGuard
open ForestLine.Executable (Desk Diary Frontline pointOn)
open PortChart.Exit
open PortChart.Exit.Reopen.Gauge (Docket)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {h : Harvest F P} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
  {i b k j r : Nat} {q : Key} {L : List Nat} {qs : List Key}


def locate (s : Frontline F P) (w : Books P) (i : Nat) := (indexKeys s w i).headD 0
def real (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P) (i : Nat) :=
  Slice.readReal sc u w (locate s w i) i
def word (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P) (i : Nat) :=
  Slice.readWord sc u w (locate s w i) i

theorem lookup (net : Network u s.desk s.mark w) (ports : Ports s.desk s.mark w)
    (mb : s.mark (s.desk.s.g.block i)=some b) :
    locate s w i ∈ w.cs ∧ b=w.stalk (locate s w i) := by
  obtain ⟨a,ma,d⟩:=ports.top _ _ mb
  have off:=(net.marks _ _ mb).2.2 _ ma
  have ne:=(net.own _ ma _ ma).mpr rfl
  have eq : b=w.stalk a := by unfold Books.stalk;split<;>grind
  have mem : a∈indexKeys s w i := List.mem_filter.mpr ⟨ma,by simp [mb,eq]⟩
  have hit : locate s w i∈indexKeys s w i := by
    unfold locate
    cases e : indexKeys s w i with
    | nil => rw [e] at mem; contradiction
    | cons => exact List.mem_cons_self
  obtain ⟨m,t⟩ := List.mem_filter.mp hit
  exact ⟨m,Option.some.inj (mb.symm.trans (of_decide_eq_true t))⟩

structure Recovered (L M : List Nat) (count : Nat) : Prop where
  same : L.Perm M
  nonempty : 0<L.length
  real : count≤L.length+1

theorem reconstruct (v : Harvest.Present sc u s w) (d : Docket w)
    (lib : Library u s w routes storage) (use : InPlay s.desk i)
    (mb : s.mark (s.desk.s.g.block i)=some b) (ne : i≠b) :
    Recovered (indexWords s w storage i) (word sc u s w i) (real sc u s w i).length := by
  obtain ⟨m,hit⟩:=lookup v.base.escrow.toNetwork v.base.ports mb
  have key:=lib.member _ _ use mb ne _ m hit
  obtain ⟨vol,occ,axis⟩:=lib.stored _ m _ key
  have a : Slice u s w (locate s w i) (indexWords s w storage i) := Slice.ofVolume vol axis
  obtain ⟨_,mat,_⟩:=vol.only
  have perm:=a.readPerm v.base m d v.even v.free vol.here mat occ
  have len:=(a.realPerm v.base m d v.even v.free vol.here mat).length_eq
  have page:=(a.paired v.base m).length_eq
  rw [List.length_cons,List.length_append] at page
  refine ⟨perm,List.length_pos_of_mem vol.here,?_⟩
  unfold real
  omega

#print axioms reconstruct
end PortEpoch.Physical.Sparse
