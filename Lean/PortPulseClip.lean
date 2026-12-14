import PortPulseTrace
import PortPulseRetire

/-! Link an actual compacted fork to a new rank ticket, provably
distinct sparse-release lanes, and all old spending. Name the expanded
root first; no need to assume a ledger with unknown validity. -/
namespace PortPulse
open Lean.Grind ParityMachine ParityCode ParityPrice
open PortChart PortChart.Exit PortChart.Exit.Sweeper
open PortChart.Exit.Potential (keys white key fresh keyIn narrow rank)
open ForestLine.Executable (Desk Fork Cutout Frontline)
open ForestLine.Executable.Desk (Response)
open PortLedger (Outside Valid created absorbed)
open PortFreshPairs (demand)
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {F P : Type} {g : Nat} {s q z y : Frontline F P} {i j k r t d n p m : Nat}
    {b a : Archive}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {w v w' : Books P} {δ : Lex P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

open PortBill (lines)
open PortClip (Linked Renew)
open PortPulseRetire (edge Route)

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem edge_eq (g : Nat) (b : Archive) (a : Desk F P) (c : Cutout) :
    edge (book g (renameAt g b a c).calls)=edge (waiting g b.calls)+(c.keys a.s.g.block).length := by
  have kids := children_make (next g b.calls) ((c.keys a.s.g.block).map b.tag)
  change (fold g b.calls b.tag _).sons=_ at kids
  unfold edge absorbed PortLedger.expanded
  simp only [book,waiting,renameAt,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,kids,List.length_append,List.length_map]
  have eq : (fold g b.calls b.tag (c.keys a.s.g.block)).drops=[] := rfl
  rw [eq]
  exact Nat.add_right_comm (sons b.calls).length (c.keys a.s.g.block).length
    (b.calls.flatMap Outside.drops).length

variable {log : PortPrefix.Book F P} {c : Cutout}

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem Emission.renew (h : Emission (lines u.m u.n) s b a)
    (old : Linked u log (waiting (lines u.m u.n) b.calls)) :
    Renew u log (waiting (lines u.m u.n) b.calls) (book (lines u.m u.n) a.calls) :=
  ⟨old,h.grow,rfl⟩

theorem Names.event (h : Names g s b) (phase : OpenPhase sc u s w)
    (cl : Clear s) (hit : s.desk.meet=some (i,j))
    (same : s.desk.ancestorAt i=s.desk.ancestorAt j) :
    let c := s.desk.indexedFork i j
    let a := renameAt g b s.desk c
    Emission g s b a ∧
      demand (book g a.calls)=demand (waiting g b.calls)+1 ∧
      s.desk.route s.mark c=.fuse ∧
      edge (book g a.calls)=edge (waiting g b.calls)+(c.keys s.desk.s.g.block).length := by
  have step : s.next=some (s.joining i j) := by simp [Frontline.next,hit,same]
  have paid := (h.progress phase cl step).2
  rw [receipt,hit] at paid
  have amount := paid.due
  rw [hit] at amount
  exact ⟨paid,amount,(cl.structural phase hit same).1,edge_eq _ _ _ _⟩

theorem Names.release (h : Names (lines u.m u.n) s b) (phase : OpenPhase sc u s w)
    (cl : Clear s) (hit : s.desk.meet=some (i,j))
    (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (old : Linked u log (waiting (lines u.m u.n) b.calls))
    {ds : List Nat} (bound : ds.length≤((s.desk.indexedFork i j).keys s.desk.s.g.block).length)
    {o : FiveStore.Op F} (one : FiveStoreBudget.credit o=1) (k : Nat) :
    let g := lines u.m u.n
    let d := waiting g b.calls
    let e := book g (renameAt g b s.desk (s.desk.indexedFork i j)).calls
    Valid g e ∧ Renew u log d e ∧ demand e=demand d+1 ∧
      Route u (PortClip.append log o k) d e ∧ edge d+ds.length≤edge e := by
  obtain ⟨emit,up,_,cost⟩ := h.event phase cl hit same
  have renew := emit.renew old
  exact ⟨emit.after,renew,up,PortPulseRetire.normal renew emit.after up rfl one k,
    Nat.le_trans (Nat.add_le_add_left bound _) (Nat.le_of_eq cost.symm)⟩

#print axioms edge_eq
#print axioms Names.event
#print axioms Names.release
end PortPulse
