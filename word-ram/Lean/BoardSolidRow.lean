import BoardOrderedCell
/-!
The other kind of child is a proper normal. Its designated pendant
and a nonempty odd sector are both present in the old word. Positivity
of the mask follows from its proper nesting, not from a timing premise.
-/
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine RebuildBorderShape RebuildRep BoardCalendar ParityBR ParitySenderCuts BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k g r e p t d : Nat} {l : Log F P} {a : Diary} {L : List Nat}
  (h : Station sc u s w) (mk : k∈w.cs) (pay : w.falling s.desk s.mark k = true)
local notation "D" => (bud h.board.w k)
local notation "T" => (tip h.board.w k)
local notation "A" => s.desk.s
local notation "Y" => (s.desk.s.entry D)
local notation "W" => (w.wires s.desk)
variable {key mate : Nat → Nat} {pool : Nat → Roster}
open PortController
variable {δ : Lex P} 
  (even : u.m%2=0) (routes : Nat→List Nat)
local notation "Next" => (w.tick s.desk s.mark δ)
local notation "Q" => (bookTiles L T Y key pool mate)
local notation "R" => (father s.desk D)
local notation "Prior" => (l.before (h.shiftBoard δ) δ)
local notation "Key" => (splitKey u w k)
local notation "Pack" => (splitPool u w k routes)
open RebuildGeometry (slot)

variable (v : Door h k L) (plan : KeyPlan h k key pool) (index : Nat)
  (cell0 : cell L (tip h.board.w k) key index)
include h mk pay

variable (full : ∀ e∈graph u,e.1∈L++[bud h.board.w k] ↔ e.2∈L++[bud h.board.w k])
  (visited : w.Visits (L++[bud h.board.w k])) (mass : Substantial s.desk s.mark w)
include v plan cell0

include visited mass in
theorem solidRow (armed : occupied w k key index=true) :
    Row L T key pool (W) index := by
  obtain ⟨j,mj,stem,entered,head,_,cut⟩ := plan.census.head _ armed
  have old := List.mem_of_mem_erase mj
  obtain ⟨stalkOff,stalkLive,tipOff,tipLive⟩ := h.oldGate mk mj
  have axis : (pool index).stem∈s.desk.shelf.axes :=
    stem.symm ▸ (h.escrow.stalk old).1
  have positive := h.childPaid mk pay mass mj
    ((h.escrow.stalk old).2.1.symm.trans (by
      rw [←stem];exact ((h.tagAll mk pay axis).mp entered).1))
  have formula : ∀ x∈L, w.sets j x=true ↔ piece key pool T index x := by
    intro x mx
    obtain ⟨m,on⟩ := v.reach _ mx
    by_cases end0 : x=T
    · subst x
      simp only [h.atTip mk pay mj,piece,ne_eq,not_true_eq_false,false_and,
        Bool.false_eq_true]
    rw [cut x m (h.under mk pay on end0)]
    exact ⟨fun t=>⟨end0,t.2⟩,fun t=>⟨on,t.2⟩⟩
  obtain ⟨i,mi,nt,eq⟩ := cell0
  obtain ⟨pair,traced⟩ := visited j old
  have first : (w.link j).1∈L++[D] := by
    by_cases direct : i=(pool index).stem
    · have m : w.stalk j∈L++[D] :=
        List.mem_append_left _ ((direct.trans stem) ▸ mi)
      unfold Books.stalk at m
      split at m
      · exact pair.mpr m
      exact m
    exact traced _ (List.mem_append_left _ mi) ((formula i mi).mpr ⟨nt,eq,direct⟩)
  have second := pair.mp first
  have found : w.stalk j∈L++[D] ∧ w.tip j∈L++[D] := by
    unfold Books.stalk Books.tip
    split <;> exact ⟨by assumption,by assumption⟩
  have start : w.stalk j∈L := (List.mem_append.mp found.1).resolve_right
    (fun e=>stalkOff (List.mem_singleton.mp e))
  have last0 : w.tip j∈L := (List.mem_append.mp found.2).resolve_right
    (fun e=>tipOff (List.mem_singleton.mp e))
  exact ⟨⟨stem.symm ▸ start,fun eq=>stalkLive (stem.symm.trans eq),head⟩,
    ⟨_,last0,(formula _ last0).mp (h.escrow.tipData old).2⟩,
    .inr ⟨w.sets j,⟨j,old,positive,rfl⟩,formula⟩⟩

include full visited mass in
omit cell0 in
theorem structuralParts : Parts L T key pool (W) := by
  have rows (y : Nat) (present : cell L T key y) : Row L T key pool (W) y := by
    cases state : occupied w k key y with
    | true => exact h.solidRow mk pay v plan y present visited mass state
    | false => exact h.realRow mk v plan y present full state
  exact ⟨fun _ m=>(rows _ m).root,fun _ m=>(rows _ m).occupied,fun _ m=>(rows _ m).mark⟩

#print axioms solidRow
#print axioms structuralParts
end PortChart.Exit.Station
