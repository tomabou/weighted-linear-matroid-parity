import BoardChronicleRecord
namespace PortChart.Exit.Chronicle
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open PortController (grand)
open FiveRoundsLedger (Family below nodes kids)
open PortLedger (Forest Valid Record cuts FamilyDrop)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
variable {F P : Type} [IntModule P] [LE P] {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w v : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y a b g : Nat} {L : List Nat} {f : Family} {d : Record} {label : Nat→Nat}
variable [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D r t : Nat} {c : Cutout}
open PortPivot ParityLayout ParitySenderTrack
open ForestLine.Executable (Cutout)
local notation "At" => s.desk.s.g.block
local notation "Gate" => s.desk.s.gate
local notation "Span" => c.keys s.desk.s.g.block
local notation "New" => w.folder s.desk c t b
local notation "K" => Desk.spare w.cs
open PortLedger (Outside Valid Record UniqueIn)
open PortPulse (Calls pause active make)
open FiveScanOuter (Chain)
variable {o : PortLedger.Outside} {prior : Calls} {δ : Lex P} {new : Record}

theorem null (x:Nat) (m:x∈d.pool) : x≠assign g d :=
  fun e=>Nat.not_lt_of_ge (Nat.le_add_left _ _) (Desk.spareGt (e ▸ m))

namespace Lineage
variable (p:Lineage u w d label) (q:Insert u w v label k L)
    (b₀:Added d new (assign (grand u) d) L)
local notation "X" => assign (grand u) d
include p q b₀
theorem survivor : Valid (grand u) new := by
  have a:=p.valid
  have w₀:=q.unlocked p.place
  have ne:(X)∉d.pool:=fun m=>null _ m rfl
  have room : d.pool⊆new.pool:=by rw [b₀.pool];exact List.subset_append_left _ _
  have inside : new.localEvents=d.localEvents:=by unfold Record.localEvents;rw [b₀.localPart]
  refine ⟨by rw [b₀.start];exact a.initial, by rw [b₀.packed];exact w₀.sound a.final _,
    by rw [b₀.orig];exact a.lines,?_,?_,?_,?_,?_,b₀.linked,?_,?_,?_,?_,?_⟩
  · rw [b₀.roots,b₀.packed]
    refine ⟨PortSnoc.snocDistinct a.survives.1 (fun m=>ne (List.mem_append_right _ m)),?_⟩
    intro i m
    rw [roots q.live]
    exact (List.mem_append.mp m).elim (fun n=>.inr (a.survives.2 n))
      (fun n=>.inl (List.mem_singleton.mp n))
  · rw [b₀.ends,b₀.start];exact a.old
  · rw [b₀.branches]
    refine ⟨List.nodup_append.mpr ⟨a.once.1,w₀.chosen,?_⟩,?_⟩
    · intro i m j n e
      obtain ⟨r,_,arc⟩:=p.spent _ m
      exact w₀.exposed _ n (e ▸ hasParent.mpr ⟨r,arc⟩)
    exact List.append_subset.mpr ⟨List.Subset.trans a.once.2 room,
      List.Subset.trans w₀.proper (List.Subset.trans p.reserve room)⟩
  · rw [b₀.moves];exact ⟨a.discovered.1,List.Subset.trans a.discovered.2 room⟩
  · rw [b₀.links];exact ⟨a.promoted.1,List.Subset.trans a.promoted.2 room⟩
  · rw [b₀.localPart,b₀.packed]
    exact ⟨a.parents.1,fun _ m=>(roots q.live).mpr (.inr (a.parents.2 m))⟩
  · rw [b₀.localPart];exact a.localProgress
  · rw [b₀.spare];exact a.firstUnits
  · rw [b₀.spare,inside];exact a.consumed
  rw [b₀.spare,inside];exact a.unary

theorem posted : Lineage u v new (issue label k (X)) := by
  have ne:(X)∉d.pool:=fun m=>null _ m rfl
  have root:=q.root p.place (x:=X) (Nat.le_add_right _ _) (fun m=>ne (p.recorded m))
  refine ⟨by rw [b₀.packed];exact root,p.survivor q b₀,b₀.orig.trans p.ordinary,
    b₀.localPart.trans p.external,?_,?_,?_⟩
  · intro a h
    rw [b₀.start,b₀.roots]
    rw [b₀.packed,roots q.live] at h
    rcases h with e|m
    · exact .inr (List.mem_append_right _ (List.mem_singleton.mpr e))
    exact (p.origin _ m).imp_right (fun n=>List.mem_append_left _ n)
  · intro a h
    rw [b₀.ends]
    rw [b₀.packed,roots q.live] at h
    rcases h with e|m
    · intro drop
      exact null a (List.mem_append_left _ (List.mem_append_right _ (p.valid.old.2 drop))) e
    exact p.surviving _ m
  intro a h
  rw [b₀.branches] at h
  rw [b₀.roots,b₀.packed]
  rcases List.mem_append.mp h with m|n
  · obtain ⟨i,t,u₀⟩:=p.spent _ m
    exact ⟨i,List.mem_append_left _ t,branches.mpr (.inr u₀)⟩
  exact ⟨_,List.mem_append_right _ List.mem_cons_self,branches.mpr (.inl ⟨rfl,n⟩)⟩
end Lineage

variable {z:Frontline F P}
theorem join (p:Lineage u w d label) (q:Insert u w v label k L)
    (b₀:Added d new (assign (grand u) d) L)
    (carry:∀j∈w.cs,label j∈d.out.flatMap Outside.create→Sealed z v j)
    (born:Sealed z v k) :
    Active u z v new (issue label k (assign (grand u) d)) := by
  refine ⟨p.posted q b₀,?_,b₀.ready⟩
  intro j m b
  rw [q.keys] at m
  rcases List.mem_cons.mp m with rfl|n
  · exact born
  rw [issue,ite_eq_right (q.key n),b₀.roots,List.mem_append,List.mem_singleton] at b
  exact carry _ n (b.resolve_right (null _ (p.recorded ((p.place.reach _).mpr ⟨_,n,rfl⟩))))


#print axioms join
#print axioms Lineage.posted
end PortChart.Exit.Chronicle
