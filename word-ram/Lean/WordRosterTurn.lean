import WordRosterOrder
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

theorem allowance (a : H.Contact sc u) (m : k∈H.ledger.cs)
    (sub : B⊆H.ledger.cs) (nd : B.Nodup) :
    ((B.map (fun j=>(H.ledger.link j).1)).filter (H.board.gate k).mark).length =
    ((B.map (fun j=>(H.ledger.link j).2)).filter (H.board.gate k).mark).length +
      (if k∈B then 1 else 0) := by
  induction B with
  | nil=>simp
  | cons j B ih=>
    obtain ⟨ne,nd⟩:=List.nodup_cons.mp nd
    have t:=ih (fun _ e=>sub (List.mem_cons_of_mem _ e)) nd
    have e:=sides a m (sub List.mem_cons_self)
    by_cases eq : j=k
    · subst j
      rw [ite_eq_left rfl] at e
      simp only [List.map_cons,List.filter_cons_of_pos e.1,List.filter_cons_of_neg (by rw [e.2];decide :
        ¬ (H.board.gate k).mark (H.ledger.link k).2=true),List.length_cons,t,
        ite_eq_right ne,ite_eq_left (List.mem_cons_self ..),Nat.add_zero]
    rw [ite_eq_right eq] at e
    simp only [List.map_cons,List.filter_cons,e,List.mem_cons,show k≠j from Ne.symm eq,false_or]
    split <;>simp only [List.length_cons,t] <;>omega

theorem bias (a : H.Contact sc u) (m : k∈H.board.new) :
    (H.board.U.filter (H.board.gate k).mark).length =
    (H.board.W.filter (H.board.gate k).mark).length+1 := by
  have nd := a.annotation.all.nodup_iff.mpr a.annotation.ids
  have z:=allowance (B:=H.board.new) a (a.visitedFee m).1
    (fun _ l=>(a.visitedFee l).1) (List.nodup_append.mp nd).2.1
  rw [ite_eq_left m,(a.usedSlots.1.filter _).length_eq,(a.usedSlots.2.filter _).length_eq] at z
  exact z

theorem realAt (a : H.Contact sc u) (m : k∈H.ledger.cs) :
    H.board.R.filter (H.board.gate k).mark=H.board.R.filter (mark H k) ∧
    H.board.Z.filter (H.board.gate k).mark=H.board.Z.filter (mark H k) := by
  constructor <;>apply List.filter_congr
  · intro i mi
    apply signed a m
    change i∈ParityBare.take H.front.desk.shelf.B H.walk at mi
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mp mi).1)
  intro i mi
  apply signed a m
  change i∈ParityBare.take H.front.desk.shelf.N H.walk at mi
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_filter.mp mi).1)

def rotate (H : Harvest F P) (k : Nat) :=
  hits H k && decide ((H.board.R.filter (mark H k)).length < (H.board.Z.filter (mark H k)).length)

theorem direction (r : H.Restart sc u routes) (m : k∈H.ledger.cs) :
    flip H k=rotate H k := by
  have a:=r.contact
  have ne : (H.board.gate k).row≠(H.board.gate k).col:=by
    intro eq
    have z:=(H.board.gate k).mr
    rw [eq,(H.board.gate k).mc] at z
    contradiction
  unfold WordOrbit.Packed.flip Proposal.active ParityConnectSlots.prepare rotate
  by_cases on : k∈H.board.new
  · have p:=(a.visitedFee on).2.2
    have nz : pop (H.board.zones k) (H.board.X++H.board.Y)≠0:=by omega
    rw [ite_eq_right nz,(fee r m).mp on,Bool.true_and]
    have ⟨v,z⟩:=realAt a m
    unfold turn Proposal.X Proposal.Y
    rw [List.filter_append,List.filter_append,List.length_append,List.length_append,
      bias a on,v,z]
    split
    next h=>rw [decide_eq_false ne,decide_eq_false (by omega)]
    next h=>rw [decide_eq_true (show (swapGate (H.board.gate k)).row=(H.board.gate k).col from rfl),
      decide_eq_true (by omega)]
  have old := (List.mem_append.mp (a.annotation.all.mem_iff.mpr m)).resolve_right on
  have no : hits H k=false:=Bool.eq_false_iff.mpr (fun h=>on ((fee r m).mpr h))
  rw [no,Bool.false_and,ite_eq_left (a.annotation.scan.missed k old),decide_eq_false ne]

#print axioms direction

end Roster
end Salary
end WordRAM.Native.Low32

