import PortClassRun
import PortRecordReserve
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Each generated block meets the record sorter's exact physical input ABI,
including its strict order and label-size hypotheses. -/
namespace PortClass
open Lean.Grind ParityMachine ParityCode ParityRectRun PortChart
open PortRoster (Roster Slot)
open PeelArray (Block)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P}
    {M B Q T i j k A p q l d : Nat} {r : Roster} {g : Nat→Nat}
    {plus row : Bool} {L : List Nat}

open PortRecordScale (Source)
variable {n : Nat}

theorem ordered (M : Nat) (r : Roster) (g : Nat→Nat) (plus row : Bool) :
    (group M r g plus row).Pairwise (· < ·) := by
  exact List.pairwise_lt_range.filter _

theorem Done.sources (h : Done x y M Q r g) (hn : 0<n) (small : M≤8*n)
    (low : 103≤Q) (high : Q+4*M≤x.index 97) (dim : x.index 1=64*n)
    (base : 100≤x.index 23) (arena : x.index 23+64*n≤x.index 97) :
    Source y n 27 28 (group M r g true true) ∧
    Source y n 29 30 (group M r g true false) ∧
    Source y n 31 32 (group M r g false true) ∧
    Source y n 33 34 (group M r g false false) := by
  have a := h.keep 1 (by decide) (by omega)
  have b := h.keep 23 (by decide) (by omega)
  have c := h.keep 97 (by decide) (by omega)
  have S {l t : Nat} {pr rw : Bool} (z : Out y l t (group M r g pr rw))
      (hl : l<59) (ht : t<59) (lo : Q≤y.index l) (hi : y.index t≤Q+4*M) :
      Source y n l t (group M r g pr rw) :=
    ⟨hn,by omega,by omega,by omega,hl,ht,by omega,by omega,z.stop.symm,z.data,
      ordered _ _ _ _ _,fun _ m=>Nat.lt_of_lt_of_le (member.mp m).1 small⟩
  have a₀ := h.start
  have a₁ := h.pr.stop
  have a₂ := h.pc.stop
  have a₃ := h.ir.stop
  have a₄ := h.ic.stop
  have e := h.order
  have d := h.bound
  exact ⟨S h.pr (by decide) (by decide) (by omega) (by omega),
    S h.pc (by decide) (by decide) (by omega) (by omega),
    S h.ir (by decide) (by decide) (by omega) (by omega),
    S h.ic (by decide) (by decide) (by omega) (by omega)⟩

#print axioms ordered
#print axioms Done.sources
end PortClass
