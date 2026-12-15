import BoardLibrary
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Store the local matching separately for every nested cut. Reading a
current terminal compares actual displayed buds, so it is independent of
the active positive or negative orientation of the exposed parent. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
open Sweeper (Weather Witness Clear Pass Repair)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800
variable {F P : Type} {u : Input F P} {a : Desk F P} {s z : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat} {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}
open ParityBR ParityBRUnique ParitySenderCuts
open SinglePortStart PortController ParityDefect
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  [LT P] [Std.LawfulOrderLT P] {δ : Lex P}

variable {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
set_option linter.unusedSectionVars false


def indexKeys (s : Frontline F P) (w : Books P) (i : Nat) :=
  w.cs.filter (fun k=>decide (s.mark (s.desk.s.g.block i)=some (w.stalk k)))

def indexWords (s : Frontline F P) (w : Books P) (storage : Nat→Nat→List Nat) (i : Nat) :=
  storage ((indexKeys s w i).headD 0) i

theorem exposedKey (net : Network u s.desk s.mark w) (ports : Ports s.desk s.mark w)
    (mb : s.mark (s.desk.s.g.block i)=some b) :
    ∃ k∈w.cs,b=w.stalk k ∧ indexWords s w storage i=storage k i := by
  obtain ⟨j,mj,which,_⟩ := ports.top _ _ mb
  have off := (net.marks _ _ mb).2.2 _ mj
  have ne := (net.own _ mj _ mj).mpr rfl
  have eq : b=w.stalk j := by unfold Books.stalk;split<;>grind
  have mem : j∈indexKeys s w i := List.mem_filter.mpr ⟨mj,by simp [mb,eq]⟩
  have head : (indexKeys s w i).headD 0∈indexKeys s w i := by
    cases e : indexKeys s w i with
    | nil => rw [e] at mem; contradiction
    | cons => exact List.mem_cons_self
  obtain ⟨m,t⟩ := List.mem_filter.mp head
  exact ⟨_,m,Option.some.inj (mb.symm.trans (of_decide_eq_true t)),rfl⟩

theorem Volume.active (q : Volume u a w i b L) (off : ∀ k∈w.cs,w.sets k b=false) :
    Ward u a w i b L := by
  refine ⟨q.here,q.nd,q.axis,q.group,⟨q.real,?_⟩,q.only⟩
  intro k mk
  exact ⟨(q.saved k mk).1,fun _ mj=>(q.saved k mk).2 _ mj (off k mk)⟩

theorem Ward.volume (q : Ward u a w i b L) : Volume u a w i b L := by
  refine ⟨q.here,q.nd,q.axis,q.group,q.whole.real,?_,q.only⟩
  intro k mk
  exact ⟨(q.whole.saved k mk).1,fun _ mj _=>(q.whole.saved k mk).2 _ mj⟩

theorem Library.read (net : Network u s.desk s.mark w) (ports : Ports s.desk s.mark w)
    (p : Library u s w routes storage) :
    WordStock u s w (indexWords s w storage) := by
  intro i b ci mb ne
  obtain ⟨k,mk,e,wrd⟩ := exposedKey (storage:=storage) net ports mb
  obtain ⟨q,a,_⟩ := p.stored _ mk _ (p.member _ _ ci mb ne k mk e)
  rw [wrd,e]
  exact ⟨q.active (e ▸ (net.marks _ _ mb).2.2),a⟩

theorem Library.empty (none : w.cs=[]) : Library u s w routes storage := by
  constructor
  · intro _ m; rw [none] at m; contradiction
  intro _ _ _ _ _ _ m; rw [none] at m; contradiction

#print axioms exposedKey
#print axioms Volume.active
#print axioms Ward.volume
#print axioms Library.read
#print axioms Library.empty
end PortChart.Exit
