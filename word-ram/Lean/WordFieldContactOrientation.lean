import WordFieldContactTally
import ParityConnectSlots

namespace WordRAM.FieldCPU.ContactSeed.Tally
open WordRAM Native ParityConnectGate ParityConnectSlots ParityGateGeo ParityBud ParityPeelPass
set_option maxHeartbeats 800000
set_option maxRecDepth 9000

def keepOrder (tip : Bool) (row col : Nat) : Bool :=
  if tip then decide (col<row) else decide (row<col)

theorem tipMark (p : Gate Nat) (S : Nat→Bool)
    (zone : ∀i,inside p i↔S i=true) :
    p.mark=if p.tipRow then S else (fun i=> ! S i) := by
  funext i
  have m := zone i
  unfold inside at m
  cases t : p.tipRow <;> cases s : S i <;> cases g : p.mark i <;> simp_all

theorem switchSides (p : Gate Nat) (S : Nat→Bool) (L R : List Nat) (N : Nat)
    (zone : ∀i,inside p i↔S i=true)
    (nl : L.Nodup) (nr : R.Nodup) (cl : ∀i∈L,i<N) (cr : ∀i∈R,i<N)
    (balance : L.length=R.length) :
    turn L R p = if keepOrder p.tipRow (total S L N) (total S R N) then p else swapGate p := by
  classical
  have lin := counts S L N nl cl
  have rin := counts S R N nr cr
  have lc : (L.filter S).length+(L.filter (fun i=> ! S i)).length=L.length := by
    simpa only [List.length_append] using (ParityLayout.filter_split L S).length_eq.symm
  have rc : (R.filter S).length+(R.filter (fun i=> ! S i)).length=R.length := by
    simpa only [List.length_append] using (ParityLayout.filter_split R S).length_eq.symm
  rw [turn,tipMark p S zone,keepOrder,lin,rin]
  cases t:p.tipRow
  · have iff : (R.filter (fun i=> !S i)).length<(L.filter (fun i=> !S i)).length ↔
        (L.filter S).length<(R.filter S).length := by omega
    simp only [Bool.false_eq_true,ite_false,decide_eq_true_eq,iff]
  · simp

theorem prepared (p : Gate Nat) (S : Nat→Bool) (L R : List Nat) (N : Nat)
    (zone : ∀i,inside p i↔S i=true)
    (nl : L.Nodup) (nr : R.Nodup) (cl : ∀i∈L,i<N) (cr : ∀i∈R,i<N)
    (balance : L.length=R.length) (nz : ParityBud.pop S (L++R)≠0) :
    prepare (fun (_ : Unit)=>S) (fun _=>p) L R () =
      (if keepOrder p.tipRow (total S L N) (total S R N) then p else swapGate p) := by
  classical
  change (if ParityBud.pop S (L++R)=0 then p else turn L R p)=_
  rw [ite_eq_right nz]
  exact switchSides p S L R N zone nl nr cl cr balance

#print axioms prepared
end WordRAM.FieldCPU.ContactSeed.Tally
