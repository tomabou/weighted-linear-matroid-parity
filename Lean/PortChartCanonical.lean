import PortChartFinish
import ParityDecode

/-! The terminal basis need not have its paired columns in output order. A zero-defect labelled basis determines the canonical choice and cannot contain any launch pair, even though optimization ran on the sheared matrix. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


open ParityDefect (defect)
open ParityDecode (picked reorder)
open PortPivot (Aligned)
namespace Exit
variable {B N : List Nat}

def graph (u : Input F P) := ordinary u ++ units u
def rest (u : Input F P) (B : List Nat) := (graph u).filter (fun e=>!(picked B e))

structure Ordered (u : Input F P) (B N : List Nat) : Prop where
  part : (graph u).Perm (chosen u B ++ rest u B)
  rows : B.Perm (ends (chosen u B))
  cols : N.Perm (ends (rest u B))
  clean : ∀ e∈chosen u B, e∉units u

omit [IntModule P] [LE P] [DecidableLE P] in
theorem canonical (even : u.m%2=0) (part : (ends (graph u)).Perm (B++N))
    (basis : Basis (normalized u) u.rows B) (done : defect B (graph u)=0) :
    Ordered u B N := by
  have nd : (ends (graph u)).Nodup := by rw [graph,fullLabels u even];exact List.nodup_range
  obtain ⟨p,q⟩ := reorder part nd done
  have aligned : Aligned ((graph u).filter (picked B)) :=
    fun e he=>PortPivot.aligned even e (List.mem_filter.mp he).1
  have raw : Basis (augmented u) u.rows (ends ((graph u).filter (picked B))) :=
    (shear_basis (p:=amount u) aligned).mp (ParityTerminal.basis_perm _ _ basis p)
  have no := excludesPair u raw
  have eq : (graph u).filter (picked B)=chosen u B := by
    rw [graph,List.filter_append]
    have e : (units u).filter (picked B)=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha yes
      exact no a (List.mem_filter.mpr ⟨List.mem_append_right _ ha,yes⟩) ha
    rw [e,List.append_nil]
    rfl
  have perm := filter_split (graph u) (picked B)
  rw [eq] at p perm no
  exact ⟨perm,p,q,no⟩

omit [IntModule P] [LE P] [DecidableLE P] in
theorem selectedBasis (even : u.m%2=0) (part : (ends (graph u)).Perm (B++N))
    (basis : Basis (normalized u) u.rows B) (done : defect B (graph u)=0) :
    Basis (ParityPad.matrix u) u.rows (ends (chosen u B)) := by
  have sorted := canonical even part basis done
  have aligned : Aligned (chosen u B) :=
    fun e he=>PortPivot.aligned even e (List.mem_append_left _ (List.mem_filter.mp he).1)
  have raw : Basis (augmented u) u.rows (ends (chosen u B)) :=
    (shear_basis (p:=amount u) aligned).mp (ParityTerminal.basis_perm _ _ basis sorted.rows)
  exact (retains u even (ends_sub (show (chosen u B).Sublist (ordinary u) from
    List.filter_sublist)).subset).mp raw

#print axioms canonical
#print axioms selectedBasis
end Exit
end PortChart
