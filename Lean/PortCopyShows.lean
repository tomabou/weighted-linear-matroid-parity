import PortCopyScan
import PortCopyScope
import PortChartAmbientReplay
/-! Card orientation and cardinality are not extra preconditions.
The designated target of every installed twin is taken from its actual
card; the contact's extended layout rules out any overwrites. -/
namespace PortCopyRoster
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Replay (Untouched)
open PortTwin (Card cards)
open PortRoster (Roster Shows Encoded Layout bounds regions)
open PortRoster.Roles (Wide Notice Args Growth)
open ParityPeelPass (Gate)
open ParityInstall (Tags)
open TensorBlocks (Table)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {r : Roster} {R C : List Nat}



variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]


def Separate (R C : List Nat) (ps : List (Gate Nat)) :=
    ((R++C)++(ps.map Gate.col++ps.map Gate.row)).Nodup

theorem birth (q : Separate R C (p::ps)) :
    Growth R C p.col p.row (p.col::R) (p.row::C) ∧
      Separate (p.col::R) (p.row::C) ps := by
  refine ⟨⟨List.Perm.refl _,List.Perm.refl _,?_,?_,?_⟩,?_⟩ <;>
    simp only [Separate,List.map_cons,List.nodup_append,List.nodup_cons,List.mem_append,
      List.mem_cons] at * <;> grind

theorem shows (e : Shows n r false R C) (q : Separate R C ps) :
    Shows n (replay r ps) false (R++ps.map Gate.col) (C++ps.map Gate.row) := by
  induction ps generalizing r R C with
  | nil => simpa [replay]
  | cons p ps ih =>
    obtain ⟨a,b⟩:=birth q
    have m:=ih (a.birth e) b
    rw [replay,List.map_cons,List.map_cons]
    exact m.reorder List.perm_middle.symm List.perm_middle.symm

theorem room (x0 : ∀i∈R++C,i<N) (f : stream N x J ps) :
    ∀i∈(R++ps.map Gate.col)++(C++ps.map Gate.row),i<N := by
  have slots : ∀p∈ps,p.col<N ∧ p.row<N := by
    induction ps generalizing J with
    | nil => simp
    | cons p ps ih =>
      intro a m
      rcases List.mem_cons.mp m with rfl|z
      · exact ⟨f.1.row,f.1.col⟩
      exact ih f.2 _ z
  intro i e
  simp only [List.mem_append,List.mem_map] at e
  rcases e with (a|⟨p,b,rfl⟩)|(c|⟨p,d,rfl⟩)
  · exact x0 i (List.mem_append_left _ a)
  · exact (slots _ b).1
  · exact x0 i (List.mem_append_right _ c)
  exact (slots _ d).2

open PortChart.Exit (Harvest formerOrder)
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {sc : Scalars P} {h : Harvest F P}

theorem apart (ok : h.Contact sc u) :
    Separate h.board.beforeRows h.board.beforeCols h.board.newGates := by
  have nd:=(ParityConnect.relabel ok.annotation.labels).nd
  rw [ok.annotation.S] at nd
  have f:=(PortTwin.axes h).1.append (PortTwin.axes h).2
  have g:=(f.symm.trans (formerOrder h.front.desk.shelf h.walk))
  exact (g.append_right _).nodup_iff.mpr nd

#print axioms shows
#print axioms apart
end PortCopyRoster
