import BoardPageSlot
/-! A tip in an empty interior has its own stalk as a forced partner.
This remains valid for a zero-price pair during a fold. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable PortPivot
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] [LE P]
  {sc : Scalars P} {u : Input F P} {s z : Frontline F P} {w : Books P}
  {i j k t b r x y : Nat} {L : List Nat} {routes : Nat→List Nat}
  {storage : Nat→Nat→List Nat}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

open ParityLayout ParityConnectGate ParityPeelPass ParityBRUnique ParityBR
  ParityOptimal ParityShieldTerm ParityShieldDet ParityShieldPort ParityProgressWitness
open Reopen (H tip)
open Reopen.Gauge (start ancestorPay Docket)
variable [DecidableEq F] [DecidableLE P] {m : Nat→Nat} {K : List Nat}

open ParityProgressShape (gap)
namespace Slice
variable (p : Slice u s w k L) (h : Station sc u s w)
  (mk : k∈w.cs) (d : Docket w)
local notation "Y" => (w.stalk k::L)

variable {l : Nat} (cab : Cabinet s w)
set_option linter.unusedSimpArgs false


theorem reverseEdge (e : (w.wires s.desk).edge i j) :
    (w.wires s.desk).edge j i :=
  ⟨e.1.symm,by rw [ParityTight.sep_symm,e.2,AddCommMonoid.add_comm]⟩

include h cab
theorem gateBond (mj : j∈w.cs) :
    (w.wires s.desk).edge (tip w j) (w.stalk j) := by
  have v := docket h cab
  have t : Touch s.desk.shelf.M (tip w j) (w.stalk j) := by
    have z := (cab.kept j mj).1
    unfold tip Books.stalk
    split
    · exact .inl z
    exact .inr z
  refine ⟨t,?_⟩
  rw [ParityTight.sep_symm,sepAt (S:=w.sets) (q:=w.q) (i:=w.stalk j) (j:=tip w j) (k:=j) h.escrow.unique (fun _ m=>v.door mj m),ite_eq_left mj]
  exact (v.both mj).2.2.symm

theorem gateOnly (mj : j∈w.cs) (off : w.sets j x=false)
    (hit : Touch s.desk.shelf.M (tip w j) x) : x=w.stalk j := by
  have p := cab.kept _ mj
  have sp := h.armed.ready.live.sparse
  have row := (sp.2 _ _ p.1).1
  have col := (sp.2 _ _ p.1).2
  unfold tip at hit
  unfold Books.stalk
  split at p
  next use =>
    rw [ite_eq_left use] at hit ⊢
    exact p.2 _ off (hit.resolve_right (fun q=>Shelf.noCross sp row (sp.2 _ _ q).2))
  next use =>
    rw [ite_eq_right use] at hit ⊢
    exact p.2 _ off (hit.resolve_left (fun q=>Shelf.noCross sp (sp.2 _ _ q).1 col))

omit h cab in
theorem vacated (p : Slice u s w k L) (mj : j∈w.cs)
    (miss : (w.link j).1∉w.stalk k::L) (off : w.sets j (w.stalk k)=false) :
    ∀ x∈L,w.sets j x=false := by
  intro x mx
  exact Bool.eq_false_iff.mpr
    (fun on=>miss ((p.saved j mj).2 _ (List.mem_cons_of_mem _ mx) off on))

omit h cab in
theorem missPair (p : Slice u s w k L) (mj : j∈w.cs)
    (miss : (w.link j).1∉w.stalk k::L) :
    tip w j∉w.stalk k::L ∧ w.stalk j∉w.stalk k::L :=
  ⟨mt (p.selected mj innerTip).mp miss,mt (p.selected mj outer).mp miss⟩

include p
theorem pasteDummy (mj : j∈w.cs) (miss : (w.link j).1∉w.stalk k::L)
    (off : w.sets j (w.stalk k)=false)
    (mi : i∈L) (only : Unique (w.wires s.desk) (holes L i)) :
    Unique (w.wires s.desk) (holes (tip w j::w.stalk j::L) i) := by
  have blank := p.vacated mj miss off
  have absent := p.missPair mj miss
  have mt : tip w j∉L := fun a=>absent.1 (List.mem_cons_of_mem _ a)
  have mb : w.stalk j∉L := fun a=>absent.2 (List.mem_cons_of_mem _ a)
  have ne : tip w j≠w.stalk j := by
    intro eq
    have on := (docket h cab).both mj
    exact Bool.false_ne_true (on.2.1.symm.trans
      ((congrArg (w.sets j) eq.symm).trans on.1))
  have e := gateBond h cab mj
  have same : holes (tip w j::w.stalk j::L) i =
      (fun x=>x=tip w j ∨ x=w.stalk j ∨ holes L i x) := by
    funext x
    simp only [holes,List.mem_cons]
    grind
  rw [same]
  apply ParityConnectPad.attach only (fun a=>mt a.1) (fun a=>mb a.1) ne e (reverseEdge e)
  · left
    intro x a hit
    exact mb (gateOnly h cab mj (blank _ a.1) hit.1 ▸ a.1)
  rintro _ ⟨l,ml,_,rfl⟩
  by_cases eq : j=l
  · subst l
    right
    intro x y a _ on
    exact False.elim (Bool.false_ne_true ((blank _ a.1).symm.trans on))
  left
  have sameSide : w.sets l (w.stalk j)=w.sets l (tip w j) := (shell h cab).shared mj ml eq
  intro x y ax ay hit
  rcases ax with rfl|rfl <;> rcases ay with rfl|rfl <;> grind only

#print axioms pasteDummy
end Slice
end PortChart.Exit
