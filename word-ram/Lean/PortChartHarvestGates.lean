import PortChartCapital
import PortChartLocalExit

/-! The ledger of a computed augmentation pays exactly the odd cuts on its actual axes. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace HarvestProof
open ParityBR (Graph)
open ForestLine.Executable (Proposal)
open ParityConnectSlots ParityConnectGate ParityOptimal
variable {b : Proposal F (Lex P)} {G : Graph Nat}

open ParityPeelPass (Gate)

def hinge (b : Proposal F (Lex P)) (k : Nat) : Nat × Nat :=
  ((b.active k).row, (b.active k).col)

theorem layout (h : Annotated b G) :
    (b.dummyRows++b.dummyCols).Perm (ends ((b.old++b.new).map (hinge b))) := by
  have rows : b.dummyRows=b.gates.map Gate.row := by
    rw [Proposal.gates,List.map_append,Proposal.oldGates,h.labels.rows];rfl
  have cols : b.dummyCols=b.gates.map Gate.col := by
    rw [Proposal.gates,List.map_append,Proposal.oldGates,h.labels.cols];rfl
  rw [rows,cols,h.gates]
  have ord := split_dummy ((b.old++b.new).map (hinge b))
  simp only [dr,dc,List.map_map,Function.comp_def,hinge] at ord ⊢
  exact ord

theorem distinct (h : Annotated b G) : (b.rows++b.cols).Nodup := by
  have labels := ParityConnect.relabel h.labels
  rw [h.S] at labels
  have nd : (b.B'++b.N'++(b.D++b.E)++(b.U++b.W)++(b.C++b.T)).Nodup :=
    ParityConnectLabels.allAfter labels
  change (b.B'++(b.D++b.T)++(b.N'++(b.E++b.C))).Nodup
  simp only [List.nodup_append,List.mem_append] at nd ⊢
  grind

theorem odd (h : Annotated b G) (part : (ends (graph u)).Perm (b.B'++b.N'))
    (m : k∈b.cs) (same : ∀ e∈graph u,b.zones k e.1=b.zones k e.2) :
    pop (b.zones k) ((b.B'++b.dummyRows)++(b.N'++b.dummyCols))%2=1 := by
  rw [pop_perm _ (grouping _ _ _ _),pop_append,←pop_perm _ part,pop_perm _ (layout h)]
  have ordinary := crossing_parity (b.zones k) (graph u)
  rw [no_cross _ _ same] at ordinary
  have aux := crossing_parity (b.zones k) ((b.old++b.new).map (hinge b))
  rw [own_dummy _ _ k _ (h.all.nodup_iff.mpr h.ids) (h.all.mem_iff.mpr m)
    (fun _ key=>splitKey (h.indexed (h.all.mem_iff.mp key)).2 m)] at aux
  omega

theorem paid (h : Annotated b G)
    (cap : Capital (normalized u) u.rows b) :
    price b.signed (b.dummyRows++b.dummyCols)=price b.p b.cs := by
  rw [price_perm _ (layout h),←price_perm _ h.all]
  exact dummy_price b.signed b.p _ (hinge b) (fun _ hi=>cap.df3 _ (h.all.mem_iff.mp hi))

#print axioms odd
#print axioms paid
end HarvestProof
end Exit
end PortChart

