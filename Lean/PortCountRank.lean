import PortChartMotionCounts
import ForestStock

/-! A block census that is unchanged by clocks and scrubbing, and
strictly decreases at every discovery or actual forward fold. New
dummy axes do not add blocks: they reuse the old leader. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice
open ForestLine.Executable
open ForestLine.Executable.Desk (Response waiting compact compactEq compactNd)
open ParityGuard

namespace Potential
variable {F P : Type} {a b : Desk F P} {mark : Nat → Option Nat} {k x y i j t d : Nat}
    {c : Cutout}

def keys (a : Desk F P) := compact (a.shelf.axes.map a.s.g.block)
def white (a : Desk F P) (mark : Nat → Option Nat) :=
  (keys a).filter (fun k => decide (mark k=none))
def rank (a : Desk F P) (mark : Nat → Option Nat) :=
  a.waiting.length+(keys a).length+(white a mark).length

theorem key : k∈keys a ↔ ∃ i∈a.shelf.axes, a.s.g.block i=k := by
  rw [keys,compactEq,List.mem_map]

theorem fresh : k∈white a mark ↔ k∈keys a ∧ mark k=none := by
  simp [white]

theorem keyNd (a : Desk F P) : (keys a).Nodup := compactNd _

theorem freshNd (a : Desk F P) (m : Nat → Option Nat) : (white a m).Nodup :=
  (keyNd a).filter _

theorem rankBound (a : Desk F P) (mark : Nat → Option Nat) :
    rank a mark ≤ 3*a.shelf.axes.length := by
  have w := Nat.le_trans (Desk.waitingCost a) (List.length_filter_le _ _)
  have q : (keys a).length ≤ a.shelf.axes.length := by
    have sub : keys a ⊆ a.shelf.axes.map a.s.g.block := fun _ h => compactEq.mp h
    simpa using! ParityForecast.distinct_cost (keyNd _) sub
  have r : (white a mark).length ≤ (keys a).length := List.length_filter_le _ _
  unfold rank;omega

theorem wake (p : Roster) (old : y∈a.shelf.axes) (idle : a.s.g.role y=.idle) :
    rank (a.wake p x y) mark < rank a mark := by
  have small : (a.wake p x y).waiting.length<a.waiting.length :=
    ParityFrontier.strict (compactNd _) (a.reduced p x y).1
      ⟨a.s.g.block y,Desk.waitingEq.mpr ⟨y,old,idle,rfl⟩,(a.reduced p x y).2⟩
  have k : keys (a.wake p x y)=keys a := rfl
  have w : white (a.wake p x y) mark=white a mark := rfl
  rw [rank,k,w,rank];omega

variable [Field F] [IntModule P] [LE P] {sc : Scalars P} [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem keyIn (v : a.LiveState sc) (f : Fork v.family i j c)
    (m : a.s.activeKey c k) : k∈keys a := by
  obtain ⟨z,mz,h⟩ := f.points m
  exact key.mpr ⟨z,v.live mz,h⟩

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem narrow (fr : a.shelf.Fresh (a.tag c t d)) (plan : a.s.Plan c t d)
    (m : k∈keys (a.clip c t d)) (off : k≠a.s.tipKey c) :
    k∈keys a ∧ ¬a.s.activeKey c k := by
  obtain ⟨i,on,rfl⟩ := key.mp m
  obtain ⟨old,away,same⟩ := Band.outside fr plan on off
  rw [same]
  exact ⟨key.mpr ⟨i,old,rfl⟩,away⟩

theorem lost (v : a.LiveState sc) (f : Fork v.family i j c)
    (fr : a.shelf.Fresh (a.tag c t d)) (plan : a.s.Plan c t d)
    (stem : a.s.before c=some x)
    (legal : 2≤(c.keys a.s.g.block).length ∨ mark (a.s.tipKey c)=none) :
    rank (a.clip c t d) (Response.fuse.next a c d mark) < rank a mark := by
  have w : (a.clip c t d).waiting.length≤a.waiting.length :=
    ParityForecast.distinct_cost (compactNd _) (Desk.waitingLocal (e:=.fuse) fr)
  have tip := keyIn v f plan.tip
  have sub : keys (a.clip c t d) ⊆ keys a := by
    intro k m
    by_cases e : k=a.s.tipKey c
    · exact e.symm ▸ tip
    exact (narrow fr plan m e).1
  have excl (k) (m : k∈white (a.clip c t d) (Response.fuse.next a c d mark)) :
      k∈white a mark ∧ k≠a.s.tipKey c := by
    obtain ⟨mem,off⟩ := fresh.mp m
    have out : k≠a.s.tipKey c := by
      rintro rfl
      simp [Response.next,stem] at off
    have other := narrow fr plan mem out
    simp only [Response.next,ite_eq_right out,ite_eq_right other.2] at off
    exact ⟨fresh.mpr ⟨other.1,off⟩,out⟩
  have faded : white (a.clip c t d) (Response.fuse.next a c d mark) ⊆ white a mark :=
    fun k m => (excl k m).1
  unfold rank
  rcases legal with many|one
  · have hit : ∃ k∈c.keys a.s.g.block, k≠a.s.tipKey c := by
      apply Classical.byContradiction;intro no
      have one : c.keys a.s.g.block ⊆ [a.s.tipKey c] := by
        intro k m
        exact List.mem_singleton.mpr (Classical.byContradiction (fun e => no ⟨k,m,e⟩))
      have q := ParityForecast.distinct_cost f.keys one
      simp only [List.length_cons,List.length_nil] at q;omega
    obtain ⟨k,m,e⟩ := hit
    have sm := ParityFrontier.strict (keyNd _) sub
      ⟨k,keyIn v f m,fun z => (narrow fr plan z e).2 m⟩
    have := ParityForecast.distinct_cost (freshNd _ _) faded
    omega
  have sm := ParityFrontier.strict (freshNd _ _) faded
    ⟨a.s.tipKey c,fresh.mpr ⟨tip,one⟩,fun z => (excl _ z).2 rfl⟩
  have := ParityForecast.distinct_cost (keyNd _) sub
  omega

#print axioms key
#print axioms fresh
#print axioms keyNd
#print axioms freshNd
#print axioms rankBound
#print axioms wake
#print axioms keyIn
#print axioms narrow
#print axioms lost

end Potential
end PortChart.Exit
