import BoardPageBond
/-! Read the first absent interior pair in the enclosing-first ledger.
Its enclosing pairs, but none of its own interior, are already used. -/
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

def wanted (w : Books P) (k : Nat) (L : List Nat) (j : Nat) :=
  w.sets k (tip w j) && !(included w k L j)

def Filled (s : Frontline F P) (w : Books P) (k : Nat) (L : List Nat) :=
  ∀ x∈s.desk.shelf.D++s.desk.shelf.E, w.sets k x=true → x∈L

structure Ready (w : Books P) (k j : Nat) (L : List Nat) : Prop where
  key : j∈w.cs
  miss : (w.link j).1∉w.stalk k::L
  tipOn : w.sets k (tip w j)=true
  budOn : w.sets k (w.stalk j)=true
  off : w.sets j (w.stalk k)=false
  needed : ∀ l∈w.cs,j≠l → w.sets l (w.stalk k)=false → w.sets l (tip w j)=true →
    (w.link l).1∈w.stalk k::L

include h cab mk
theorem belowOf (ml : l∈w.cs) (on : w.sets k x=true) (yes : w.sets l x=true)
    (off : w.sets l (w.stalk k)=false) : Below w.sets l k := by
  rcases cab.top.lam k mk l ml with sub|sub|no
  · by_cases same : k=l
    · exact same ▸ (fun _ e=>e)
    have hit := (shell h cab).inside mk ml same sub (Reopen.cabin_iff.mpr (.inr rfl))
    exact False.elim (Bool.false_ne_true (off.symm.trans hit))
  · exact sub
  exact False.elim (Bool.false_ne_true ((no _ on).symm.trans yes))

include p
theorem found (flag : w.cs.find? (wanted w k L)=some j) : Ready w k j L := by
  have mj := List.mem_of_find?_eq_some flag
  have atJ : w.sets k (tip w j)=true ∧ (w.link j).1∉Y := by
    simpa [wanted,included] using List.find?_some flag
  have ne : j≠k := by
    rintro rfl
    exact atJ.2 ((p.selected mj outer).mp List.mem_cons_self)
  have sub := (docket h cab).below mj mk atJ.1
  have budOn := (shell h cab).inside mj mk ne sub (Reopen.cabin_iff.mpr (.inr rfl))
  have off : w.sets j (w.stalk k)=false :=
    Bool.eq_false_iff.mpr (fun yes=>Bool.false_ne_true
      ((h.escrow.stalk mk).2.2.symm.trans (sub _ yes)))
  refine ⟨mj,atJ.2,atJ.1,budOn,off,?_⟩
  intro l ml jl no yes
  have below := (docket h cab).below mj ml yes
  have before := belowOf h mk cab ml atJ.1 yes no
  have member := ml
  have ord := List.pairwise_reverse.mp cab.top.order
  obtain ⟨_,first,last,eq,away⟩ := List.find?_eq_some_iff_append.mp flag
  rw [eq] at ml ord
  rcases List.mem_append.mp ml with early|late
  · apply Classical.byContradiction
    intro miss
    have flagL : wanted w k L l=true := by
      simp [wanted,included,miss,before _ ((docket h cab).both member).1]
    exact Bool.false_ne_true ((show wanted w k L l=false from
      by simpa only [Bool.not_eq_true'] using away l early).symm.trans flagL)
  have rel := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1
  exact False.elim (rel l ((List.mem_cons.mp late).resolve_left (Ne.symm jl)) below)

theorem finished (none : w.cs.find? (wanted w k L)=Option.none) : Filled s w k L := by
  intro x mx on
  obtain ⟨j,mj,ax⟩ := named h mx
  have tp : w.sets k (tip w j)=true := by
    rcases marks.mp ax with rfl|rfl
    · have ne : j≠k := by
        rintro rfl
        exact Bool.false_ne_true ((h.escrow.stalk mj).2.2.symm.trans on)
      exact ((shell h cab).shared mj mk ne).symm.trans on
    exact on
  have seen : (w.link j).1∈Y := by
    apply Classical.byContradiction
    intro miss
    exact List.find?_eq_none.mp none j mj (by simp [wanted,tp,included,miss])
  have mx' := (p.selected mj ax).mpr seen
  exact (List.mem_cons.mp mx').resolve_left (fun e=>
    Bool.false_ne_true ((h.escrow.stalk mk).2.2.symm.trans (e ▸ on)))

#print axioms found
#print axioms finished
end Slice
end PortChart.Exit
