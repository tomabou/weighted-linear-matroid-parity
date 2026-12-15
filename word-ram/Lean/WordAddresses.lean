import WordCoupon
/-! New physical addresses need only a pair per chronological debit,
even when a logical vacant label is recycled. No name-equivariance
assumption about comparisons or cap tie-breaking is necessary. -/
namespace WordOrbit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}


namespace Address
open ParityBud (ends)
variable {w v : Books P} {s : Frontline F P} {i j k t d : Nat}

def New (w v : Books P) := ∃ i j : Nat, ends v.ds ⊆ i :: j :: ends w.ds

theorem none (w : Books P) : New w w :=
  ⟨0,0,fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)⟩

theorem born (w : Books P) (A : Desk F P) (c : Cutout) (t d : Nat) :
    New w (w.folder A c t d) := by
  unfold Books.folder
  cases e : A.s.before c with
  | none => exact none w
  | some r =>
    have f : Desk.spare w.cs∉w.cs := fun m => Nat.lt_irrefl _ (Desk.spareGt m)
    unfold New
    dsimp only
    rw [Books.axesAt f]
    exact ⟨_,_,List.Subset.refl _⟩

theorem reply (w : Books P) (A : Desk F P) (c : Cutout) (t d : Nat)
    (e : Desk.Response) : New w (w.respond A c t d e) := by
  cases e with
  | fuse => exact born _ _ _ _ _
  | swing | scrub => exact none _

theorem erase (w : Books P) (k : Nat) : ends (Station.forgetKey w k).ds ⊆ ends w.ds :=
  (ParityLayout.ends_sub ((List.erase_sublist (a:=k) (l:=w.cs)).map w.link)).subset

theorem weaken (h : ends v.ds ⊆ ends w.ds) {z : Books P} (n : New v z) : New w z := by
  obtain ⟨i,j,m⟩ := n
  refine ⟨i,j,?_⟩
  intro r hr
  have q := m hr
  simp only [List.mem_cons] at q ⊢
  exact q.imp id (Or.imp id (fun u => h u))

theorem stepBooks (p : Debit a D y E b) : New x.book y.book := by
  cases p.event with
  | edit _ _ =>
    change New x.book (x.book.next x.line)
    unfold Books.next
    cases x.line.desk.meet with
    | none => exact none _
    | some => exact reply _ _ _ _ _ _
  | join => exact reply _ _ _ _ _ _
  | rise | pulse => exact none _
  | @release δ l q t d k E closed _ _ _ _ _ _ old _ =>
    change New x.book q.result.book
    apply weaken (erase (x.book.tick x.pre.line.desk x.pre.line.mark δ) k)
    obtain ⟨pre,r,p,xs,app,tree,_,_,_,_,cold,hot⟩:=old.split.detail
    cases spent : q.result.spent with
    | false => rw [(cold spent).2.1]; exact none _
    | true => rw [(hot spent).2.2.2.2.1]; exact born _ _ _ _ _

abbrev axes (x : Sheet F P) := x.line.desk.shelf.axes

theorem stepAxes (p : Debit a D y E b) :
    ∃ i j : Nat, axes y ⊆ i :: j :: axes x := by
  obtain ⟨i,j,h⟩ := stepBooks p
  refine ⟨i,j,?_⟩
  intro r hr
  rcases List.mem_append.mp (p.after.state.mounted.st.rowOrder.mem_iff.mp hr) with m|m
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (a.state.mounted.st.rowOrder.mem_iff.mpr (List.mem_append_left _ m)))
  rcases List.mem_cons.mp (h m) with eq|rest
  · exact List.mem_cons.mpr (.inl eq)
  rcases List.mem_cons.mp rest with eq|o
  · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl eq))
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (a.state.mounted.st.rowOrder.mem_iff.mpr (List.mem_append_right _ o)))

#print axioms stepAxes
end Address
end WordOrbit
