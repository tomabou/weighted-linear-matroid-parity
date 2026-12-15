import WordFieldContactCopyPlan
import WordGaugeVacancy
import WordRelativeRelease

namespace WordRAM.FieldCPU.ContactSeed.CopyMap
open Lean.Grind WordRAM Native ParityCode
open ForestLine.Executable
open PortChart.Exit
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRelative.Source (Reach contactAt)
open WordRAM.Native.Low32.Chrono.Tint.Alumni (src)
open PortBill (physical)
open PortController (span)
set_option maxHeartbeats 1100000
set_option maxRecDepth 9300
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {T : TensorBlocks.Table}

theorem lengths (legal : u.Legal) (re : Reach T sc u (contactAt c).x) :
    2*(src c).front.desk.vacant≤physical u.n ∧
      ∃M,2*(src c).front.desk.vacant+2*M=physical u.n := by
  let N:=physical u.n
  let U:=src c
  have neven : N%2=0 := by unfold N physical;omega
  have le : 2*U.front.desk.vacant≤N := by
    by_cases empty:U.ledger.cs=[]
    · obtain ⟨mount,_,_,_⟩:=WordRelative.Source.Reach.authorized re
      have idx := Compact.Indexed.station mount.state.mounted.st mount.state.even
      have all := idx.all
      change (Compact.labels (PortController.span u) U.ledger).Perm U.front.desk.shelf.axes at all
      have same : Compact.labels (PortController.span u) U.ledger=List.range (PortController.span u) := by
        simp [Compact.labels,Books.ds,empty,ParityBud.ends]
      rw [same] at all
      have clip : U.front.desk.vacant≤PortController.span u := by
        apply WordOrbit.Packed.spare
        exact fun i hi=>List.mem_range.mp (all.mem_iff.mpr hi)
      have l:=legal.2.1
      unfold PortController.span N physical at *
      omega
    obtain ⟨k,mem⟩:=List.exists_mem_of_ne_nil _ empty
    have showOld : k∈(contactAt c).x.book.cs := mem
    have cap:=WordOrbit.Stamp.vacancy legal re showOld
    change 2*U.front.desk.vacant+2*k+1<N at cap
    omega
  change 2*U.front.desk.vacant≤N ∧ ∃M,2*U.front.desk.vacant+2*M=N
  exact ⟨le,N/2-U.front.desk.vacant,by omega⟩

theorem copiedFits {P : Type} {b N p : Nat} {B : Mem b} {W : Books P}
    (prior : History B W N) : ∀i<N,W.copied p i<N := by
  intro i hi
  unfold Books.copied
  by_cases head:i/2<p
  · rwa [ite_eq_left head]
  rw [ite_eq_right head]
  have l := prior.bound (i/2-p) (by omega)
  split
  · exact l.1
  exact l.2

#print axioms lengths
#print axioms copiedFits
end WordRAM.FieldCPU.ContactSeed.CopyMap
