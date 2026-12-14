import PortEpochMaterial
import PortChartRoundRelease
/-! A single negative unit before any price or owner change.  Recover all
real bits and the membership of both labels of any proper child from
ONE signed comparison walk.  No cost is claimed for traversing hidden
grandchildren; the caller requests only newly disclosed direct children. -/

namespace PortEpoch.Physical.Sparse
open Lean.Grind ParityCode ParityPrice ParityGuard
open ForestLine.Executable (Desk Diary Frontline pointOn)
open PortChart.Exit
open PortChart.Exit.Reopen.Gauge (Docket)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {h : Harvest F P} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
  {i b k j r : Nat} {q : Key} {L : List Nat} {qs : List Key}

open ParityBud (ends)
open ParitySenderTrack (generated)
open ParityGrowthFork (prior)

open PortController (grand fullLabels totalColumns)
open PortEpoch.Physical.Reader (labels)



open PortEpoch.Physical.Reader (amount)
def requestDoor (s : Frontline F P) (w : Books P) (storage : Nat→Nat→List Nat) (k : Nat) :=
  (signedNotes s.desk s.mark (indexWords s w storage)).I (w.stalk k)

def bitReal (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P) (k : Nat) :=
  labels sc (grand u) (amount s.desk (w.stalk k))

structure PageBits (u : Input F P) (w : Books P) (k : Nat) (L M : List Nat) : Prop where
  plain : ∀i,i∈M↔i∈L ∧ i<2*grand u
  child : ∀j,j∈w.cs→w.sets k (w.link j).1=true→w.sets k (w.link j).2=true→
    ((w.link j).1∈L ↔ M.any (w.sets j)=true) ∧
    ((w.link j).2∈L ↔ M.any (w.sets j)=true)

theorem doorBits (a : RoundInvariant sc u s w routes storage) (m : k∈w.cs)
    (pay : w.falling s.desk s.mark k=true) :
    PageBits u w k (requestDoor s w storage k) (bitReal sc u s w k) := by
  have h:=a.mounted.st
  have d:Docket w:=⟨a.mounted.stock.cab.top,h.escrow.unique,h.escrow.own,h.escrow.due⟩
  have marks : s.mark (s.desk.s.g.block (w.stalk k))=some (w.stalk k):=(h.flag m pay).1
  have plus : s.desk.s.g.role (w.stalk k)=.plus:=(h.flag m pay).2
  have prev:= (h.returning m pay).1
  have enter:=h.armed.ready.live.book.entrance plus prev
  have mb:= (congrArg s.mark enter.2).trans marks
  let g:=s.desk.s.entry (w.stalk k)
  obtain ⟨m₀,eq₀⟩:=lookup (i:=g) h.escrow.toNetwork h.ports mb
  have occKey:=a.prior.main.member g (w.stalk k) (.inl enter.1) mb
    (h.entryDistinct plus prev) _ m₀ eq₀
  obtain ⟨vol,occ,axis⟩:=a.prior.main.stored _ m₀ _ occKey
  have z : Slice u s w (PortEpoch.Physical.Sparse.locate s w g) (indexWords s w storage g) := Slice.ofVolume vol axis
  have eq : requestDoor s w storage k=indexWords s w storage g :=
    (signedNotes.reversed marks _).1
  rw [eq]
  have p₀:= (project a.present d a.prior.main (.inl enter.1) mb (h.entryDistinct plus prev)).1
  have f : (real sc u s w g).Perm (bitReal sc u s w k) := by
    rw [fromPrices (i:=g) a.present enter.1 (h.armed.ready.live.book.candidate plus) mb,
      AddCommMonoid.add_comm (s.desk.s.g.h g)]
    exact ParityLayout.ends_perm ((List.reverse_perm _).map _)
  have bits : ((indexWords s w storage g).filter (raw u)).Perm (bitReal sc u s w k):=p₀.trans f
  have plain (i : Nat) : i∈bitReal sc u s w k↔i∈indexWords s w storage g ∧ i<2*grand u := by
    rw [←bits.mem_iff,List.mem_filter,raw_iff a.even]
  have perm : (Slice.reals u w (PortEpoch.Physical.Sparse.locate s w g) (indexWords s w storage g)).Perm (bitReal sc u s w k):=by
    refine ParityInitBest.rearrange (List.nodup_append.mp ((z.paired h m₀).nodup_iff.mp z.nd)).1
      (bits.nodup_iff.mp ((List.nodup_cons.mp z.nd).2.filter _)) ?_
    intro i
    rw [←bits.mem_iff,List.mem_filter,raw,decide_eq_true_eq]
    exact ⟨fun h₁=>⟨z.realCount h m₀ h₁,(Slice.mem_reals.mp h₁).1⟩,
      fun m₀=>Slice.mem_reals.mpr ⟨m₀.2,List.mem_cons_of_mem _ m₀.1⟩⟩
  refine ⟨plain,?_⟩
  intro j mj x y
  have n1 : (w.link j).1 ≠ w.stalk k := fun e=>Bool.false_ne_true
    ((h.escrow.toNetwork.stalk m).2.2.symm.trans (e ▸ x))
  have n2 : (w.link j).2 ≠ w.stalk k := fun e=>Bool.false_ne_true
    ((h.escrow.toNetwork.stalk m).2.2.symm.trans (e ▸ y))
  have yes := congrArg (·=true) (z.realFlag m₀ d occ mj perm)
  have inner := (h.escrow.marks _ _ marks).2.2 j mj
  have pair:=(z.saved _ mj).1
  unfold Slice.included Slice.recorded at yes
  rw [←eq₀] at pair yes
  simp only [inner,Bool.not_false,Bool.true_and,decide_eq_true_eq,
    List.mem_cons,n1,false_or] at yes
  simp only [List.mem_cons,n1,n2,false_or] at pair
  exact ⟨Iff.of_eq yes,pair.symm.trans (Iff.of_eq yes)⟩

#print axioms doorBits
end PortEpoch.Physical.Sparse
