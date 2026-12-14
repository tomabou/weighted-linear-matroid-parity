import PortOwnerPainted

namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open ForestLine.Executable (Desk Shelf Frontline)
open Station (forgetKey)
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable {u : Input F P} {s y : Frontline F P} {w v : Books P} {k : Nat} {δ : Lex P}
  {sc : Scalars P}

theorem Network.subAxes (old : Network u s.desk s.mark w) (new : Network u y.desk y.mark v)
    (be : y.desk.shelf.B=s.desk.shelf.B) (ne : y.desk.shelf.N=s.desk.shelf.N)
    (keys : v.cs⊆w.cs) (link : v.link=w.link) {i : Nat}
    (mi : i∈y.desk.shelf.axes) : i∈s.desk.shelf.axes := by
  have ds : y.desk.shelf.D⊆s.desk.shelf.D := by
    intro j mj
    rw [new.layout.1] at mj
    rw [old.layout.1]
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp mj
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp me
    rw [link]
    exact List.mem_map_of_mem (List.mem_map_of_mem (keys mb))
  have es : y.desk.shelf.E⊆s.desk.shelf.E := by
    intro j mj
    rw [new.layout.2] at mj
    rw [old.layout.2]
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp mj
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp me
    rw [link]
    exact List.mem_map_of_mem (List.mem_map_of_mem (keys mb))
  simp only [Shelf.axes,Shelf.rows,Shelf.cols,List.mem_append,be,ne] at mi ⊢
  rcases mi with (p|p)|(p|p)
  · exact .inl (.inl p)
  · exact .inl (.inr (ds p))
  · exact .inr (.inl p)
  exact .inr (.inr (es p))

theorem Turnstile.afterForget (old : Station sc u s w)
    (new : Turnstile sc u y (forgetKey w k))
    (be : y.desk.shelf.B=s.desk.shelf.B) (ne : y.desk.shelf.N=s.desk.shelf.N)
    (i : Nat) (mi : i∈y.desk.shelf.axes) : i∈s.desk.shelf.axes :=
  old.escrow.toNetwork.subAxes new.escrow.toNetwork be ne
    (fun _ j=>List.mem_of_mem_erase j) rfl mi

theorem Turnstile.releasedAxes (old : Station sc u s w)
    (new : Turnstile sc u y (forgetKey (w.tick s.desk s.mark δ) k))
    (be : y.desk.shelf.B=s.desk.shelf.B) (ne : y.desk.shelf.N=s.desk.shelf.N)
    (i : Nat) (mi : i∈y.desk.shelf.axes) : i∈s.desk.shelf.axes :=
  old.escrow.toNetwork.subAxes new.escrow.toNetwork be ne
    (fun _ j=>List.mem_of_mem_erase j) rfl mi

#print axioms Turnstile.releasedAxes
end PortChart.Exit

