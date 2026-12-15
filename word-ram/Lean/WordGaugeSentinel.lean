import WordGaugeLive
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Relay
open WordOrbit.Parent Double
variable {d e : Nat} {A : Agenda} {oldBook newBook : Book P}


def sealCmd := Cmd.both (putAt 0 (.reg .terms) .zero) (putAt 4 .zero (.reg .terms))
theorem shiftLive (v : Live h N oldBook) (fr : Frame h out 8 0) (s : Small b 8) :
    Live out N oldBook:=by
  have eq:=fr.gr 8 s 4 (s.down (by decide)) (.inr (by decide))
  refine ⟨fun k sk=>by rw [eq];exact v.toTable k sk,?_,v.room⟩
  intro i mi;unfold parent key;rw [eq];exact v.valid i mi

theorem close (s : Boot ρ N k g) (m : tracks h 0 N (block g)) (a : Live h N g.desk.s) :
    ∃r z,Exec h ρ sealCmd z (21+29) ∧ Frame h r 8 0 ∧ Frame r z 8 4 ∧ Links z N g ∧
      Live z N g.desk.s := by
  have ss : Small b 8:=s.space.down (by decide)
  let r:=put h .gram 8 0 N (0:Nat)
  let z:=putKey r 0 N
  have fr : Frame h r 8 0:=Frame.id.put _ _
  have fz : Frame r z 8 4:=Frame.id.put _ _
  have ar:=shiftLive a fr ss
  have tr : tracks z 0 (N+1) (block g) := by
    intro i mi
    rw [fz.gr _ ss _ small_zero (.inr (by decide))]
    unfold r
    rw [read_put _ _ _ ss small_zero (s.wide.small.down (by omega)) _ _ _ (nat_fits small_zero)]
    by_cases eq:i=N
    · obtain ⟨_,_,_,v,_⟩:=s.fork
      have off:i∉g.desk.shelf.axes:=fun q=>by have:=v.scope _ q;omega
      simp [block,eq] at off ⊢;simp [off]
    rw [ite_eq_right (by omega),m i (by omega)]
  obtain ⟨table,save⟩:=ar.toTable.write (k:=0) ss s.wide.small
  have az : Live z N g.desk.s := by
    refine ⟨table,?_,a.room⟩
    intro i mi
    unfold parent z
    rw [save _ (a.room _ mi),ite_eq_right (by omega)];exact ar.valid i mi
  refine ⟨r,z,.both (.store (s.literal _ (by decide)) (s.literal _ (by decide)) (var_read s.wide) .zero)
    (.store (s.literal _ (by decide)) (s.literal _ (by decide)) zero_read (var_read s.wide)),fr,fz,⟨tr,?_⟩,az⟩
  intro i v
  obtain ⟨_,_,_,vd,_⟩:=s.fork
  rcases v with rfl|mi
  · have off:i∉g.desk.shelf.axes:=fun q=>Nat.lt_irrefl _ (vd.scope _ q)
    rw [block,ite_eq_right off,point,ite_eq_left rfl]
    exact written ss (ss.down (by decide)) small_zero s.wide.fit
  have mem:=vd.live _ mi
  rw [block,ite_eq_left mem,point,ite_eq_right (Nat.ne_of_lt (vd.scope _ mem)),
    az.toTable.read (az.room _ mi)]
  exact congrArg Nat.cast (az.valid i mi)

#print axioms close
end Relay
end WordRAM.Native.Low32.Chrono
