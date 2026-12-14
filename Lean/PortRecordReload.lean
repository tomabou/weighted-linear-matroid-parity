import PortRosterRecords

/-! The first scan uses only the frozen projection of the launch.
In particular the dense store may already have been relocated. -/
namespace PortRecordStart
open Lean.Grind ParityCode PortChart
open TensorBlocks (Table)
open PortLaunch.Records (base)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

structure Reload (t : Table) (D : Job F P) (x z : Ctrl F P) : Prop where
  layout : PortRoster.Layout t D.u z
  dim : z.index 1=D.N
  basePtr : z.index 23=base t D
  arena : z.index 23+D.N≤z.index 97
  words : ∀ i, queueBase t D.u≤i → i<extent t D.u+D.N → z.index i=x.index i
  vals : z.value=x.value

theorem Reload.apart {t : Table} {D : Job F P} {x z : Ctrl F P}
    (h : Reload t D x z) : 103≤queueBase t D.u ∧ 103≤z.index 23 := by
  have p := D.positive
  have l := PortLaunch.Records.apart t D
  rw [h.basePtr,base]
  unfold Job.N at *
  omega

#print axioms Reload.apart

end PortRecordStart
