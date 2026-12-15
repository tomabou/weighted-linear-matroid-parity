import WordFieldSubmit
import WordAuditRead
import BoardGaugeFee
import WordGaugeHeader

/-! Derive the pulse used by the publisher from the actual contact.
Only ordinary real labels in the sparse request matter: no reconstruction
of the support of a dummy gate or of any final membership flag is needed. -/
namespace WordRAM.FieldCPU.Terminal
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open PortController (answer checked kept selected mark)
open ParitySquare (Walk)
set_option maxHeartbeats 1500000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Answer}

open Native.Pane (Directory address)
open PortChart.Exit (Harvest)
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open ParityPriceDigits (count)
open PortEpoch.Physical.Sparse (reals raw raw_iff)
open ForestLine.Executable
open ParityBud (ends)
open RollCode (Tape pack)
open WordOrbit (Contact)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {X : Tape F} {name : Nat→Nat} {D N t : Nat} {s : Sheet F P} {h : Harvest F P}
  {xs : List Nat} {A : PortLedger.Record} {front back : List Code}

def bit (F : Type) [Lean.Grind.Field F] (B : List Nat) (j : Nat) : F :=
  if 2*j∈B then 1 else 0

theorem high {B : List Nat} : bit F B j≠0 ↔ 2*j∈B := by
  unfold bit
  split
  · exact ⟨fun _=>by assumption,fun _=>Ne.symm Field.zero_ne_one⟩
  simp_all

theorem decode (h : Harvest F P) :
    h.result sc u=answer u (bit F h.board.B') (u.m/2) := by
  have e : PortController.selected u (bit F h.board.B')=PortChart.chosen u h.board.B' := by
    unfold PortController.selected PortChart.chosen
    apply List.filter_congr
    intro e he
    obtain ⟨j,_,rfl⟩ := ParityPriceDigits.paired u e he
    rw [PortController.markAt]
    exact decide_eq_decide.mpr high
  unfold Harvest.result
  rw [←e]
  exact decode_all _

theorem taken (live : h.Contact sc u) (real : j∈ends (PortChart.Exit.graph u)) :
    j∈h.board.B' ↔ (j∈h.front.desk.shelf.rows ∧ j∉h.walk) ∨
      (j∉h.front.desk.shelf.rows ∧ j∈h.walk) := by
  have base:=live.phase.base
  have part:=base.armed.ready.table.part.subset real
  have rows:=base.bareBit real
  have off : j∈h.front.desk.shelf.N → j∉h.front.desk.shelf.rows :=
    fun n m=>Shelf.noCross base.armed.ready.live.sparse m (List.mem_append_left _ n)
  change j∈ParityBare.swap h.front.desk.shelf.B h.front.desk.shelf.N h.walk ↔ _
  simp only [ParityBare.swap,ParityBare.stay,ParityBare.take,List.mem_append,List.mem_filter,
    decide_eq_true_eq]
  rcases List.mem_append.mp part with b|c <;> grind

theorem flag (a : PortChart.Exit.RoundState.Rotor.Ready sc u s) (c : Contact s)
    (table : Directory b t D N X s.line name) (perm : xs.Perm (reals sc u s.harvest))
    (lt : j<count u) :
    let R := D+14*N
    12≤X.ix (R+2*j)+1 ∧ (X.ix (X.ix (R+2*j)+1)=0 ↔ (bit F s.harvest.board.B' j≠0 ↔ 2*j∉xs)) := by
  intro R
  have live:= (WordAudit.renewal a c).restart.contact
  have r : raw u (2*j)=true := (raw_iff a.state.even _).mpr (by unfold grand;omega)
  have real:=_root_.of_decide_eq_true r
  have m : 2*j∈s.line.desk.shelf.axes :=
    Desk.realAxis (live.phase.base.armed.ready.table.part.subset real)
  have p:= table.ptr _ m
  have side:=table.hdr _ m
  change X.ix (R+2*j)=_ at p
  rw [p,side.row,high,taken live real]
  have key:= (PortEpoch.Physical.Sparse.request live a.state.prior.main rfl).1
  have walk : 2*j∈xs ↔ 2*j∈s.harvest.walk := by
    rw [perm.mem_iff,←key.mem_iff,List.mem_filter,r];simp
  refine ⟨by have:=side.base;omega,?_⟩
  change 2*j∈s.line.desk.shelf.rows ↔
    ((2*j∈s.line.desk.shelf.rows ∧ 2*j∉s.harvest.walk) ∨
      (2*j∉s.line.desk.shelf.rows ∧ 2*j∈s.harvest.walk) ↔ 2*j∉xs)
  grind

#print axioms flag
#print axioms decode
end WordRAM.FieldCPU.Terminal
