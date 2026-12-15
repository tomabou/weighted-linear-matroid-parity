import WordGaugeActual
/-! Capacity of the direct-address directory on every actual source state. Neither arbitrary fresh-name Debits nor unbounded logical IDs are assumed. -/
namespace WordOrbit.Packed
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open PortLedger (Record)
open WordRelative.Source Reopen WordOrbit.Address
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {bill : Bill} {D E G : Record} {bs : List Bill}
  {N i j k d n : Nat} {s : Frontline F P} {w v : Books P}
  {T : TensorBlocks.Table} {c : Cursor sc u}

open PortBill (physical)

theorem spare {xs : List Nat} (h : ∀i∈xs,i<N) : Desk.spare xs≤N := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    rw [Desk.spare]
    exact Nat.max_le.mpr ⟨h i (List.mem_cons_self ..),ih (fun _ m=>h _ (List.mem_cons_of_mem _ m))⟩

theorem initial (a : Ready sc u x) (tr : Tracked u x D) (h : Dense (span u) x.book) :
    Room u D x.stamp := by
  have le := spare (fun _ m=>bound h a m)
  exact Nat.le_trans le (Room.init a tr)

theorem step (tr : Tracked u x D) (busy : 0<x.debt u) (e : a.step=some y)
    (p : Debit a D y E bill) (h : Room u D x.stamp) : Room u E y.stamp := by
  have fee := charge p
  apply spare
  intro i m
  have use (n : i∈axes x) : i<6*grand u+reward E := by
    have small : i<x.stamp := Desk.spareGt n
    unfold Room at h;omega
  rcases List.mem_append.mp (p.after.state.mounted.st.rowOrder.mem_iff.mp m) with mr|md
  · exact use (a.state.mounted.st.rowOrder.mem_iff.mpr (List.mem_append_left _ mr))
  by_cases low : reward E<reward D+2
  · exact use (a.state.mounted.st.rowOrder.mem_iff.mpr (List.mem_append_right _ (noNew p low md)))
  have mm := smallStep tr busy e md
  simp only [List.mem_cons] at mm
  unfold Room at h
  rcases mm with rfl|rfl|n
  · omega
  · omega
  exact use (a.state.mounted.st.rowOrder.mem_iff.mpr (List.mem_append_right _ n))

theorem used (p : Paid T sc u x D n) : Room u D x.stamp := by
  induction p with
  | start ok tr => exact initial (seed ok).ok tr (start ok)
  | move old e paid ih => exact step old.valid.2.1 old.valid.2.2.1 e paid ih
  | @renew _ _ _ c _ busy tr _ => exact initial (cycle c).2.2.2.2.1 tr (renew c)

theorem high (legal : u.Legal) (p : Reach T sc u x) :
    x.stamp≤physical u.n ∧ ∀i∈axes x,i<physical u.n := by
  obtain ⟨D,n,r⟩:=p
  have a := (used r).bound r.valid.2.1
  have b := (WordAudit.sizes legal).2.1
  have le : x.stamp≤physical u.n := by omega
  exact ⟨le,fun i m=>Nat.lt_of_lt_of_le (Desk.spareGt m) le⟩

#print axioms high
end WordOrbit.Packed
