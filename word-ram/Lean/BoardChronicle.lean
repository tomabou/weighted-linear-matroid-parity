import PortChartBearings
import PortForestReceipt
namespace PortChart.Exit.Chronicle
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open PortController (grand)
open FiveRoundsLedger (Family Fork below nodes kids)
open PortLedger (Forest Valid Record cuts FamilyDrop)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
variable {F P : Type} [IntModule P] [LE P] {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w v : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y a b g : Nat} {L : List Nat} {f : Family} {d : Record} {label : Nat→Nat}

/-- An incidence is defined on immutable labels, not reusable cut keys. -/
def Dir (f : Family) (a b : Nat) : Prop :=
  (a,b)∈f.wraps ∨ ∃e∈f.forks, e.root=a ∧ b∈kids e

theorem Dir.root (h : Dir f a b) : a∈cuts f := by
  rcases h with r|⟨e,m,rfl,_⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,r,rfl⟩)
  exact List.mem_append_right _ (List.mem_map_of_mem m)

theorem hasParent : b∈below f ↔ ∃a,Dir f a b := by
  simp only [below,List.mem_append,List.mem_map,List.mem_flatMap,Dir]
  constructor
  · rintro (⟨⟨i,j⟩,m,rfl⟩|⟨e,m,r⟩)
    · exact ⟨i,.inl m⟩
    exact ⟨e.root,.inr ⟨e,m,rfl,r⟩⟩
  rintro ⟨i,r|⟨e,m,rfl,p⟩⟩
  · exact .inl ⟨_,r,rfl⟩
  exact .inr ⟨_,m,p⟩

theorem dirDrop : Dir (FamilyDrop f k) a b ↔ a≠k ∧ Dir f a b := by
  simp only [Dir,FamilyDrop,List.mem_filter,decide_eq_true_eq]
  grind

/-- Direct labels consist of one label per ordinary line and one per
    direct child. A normal child is not confused with its physical bud. -/
def Names (u : Input F P) (w : Books P) (label : Nat→Nat) (k a : Nat) :=
  Gauge.Plain u w k a ∨ ∃ i,Child w i k ∧ label i=a

structure Placement (u : Input F P) (w : Books P) (f : Family) (label : Nat→Nat) : Prop where
  base : f.singles=List.range (grand u)
  high : ∀k∈w.cs,grand u≤label k
  inj : ∀i∈w.cs,∀j∈w.cs,label i=label j →i=j
  reach : ∀a,a∈cuts f ↔ ∃k∈w.cs,label k=a
  stems : ∀k∈w.cs,∀a,Dir f (label k) a ↔ Names u w label k a

def initial (u : Input F P) : Family := ⟨List.range (grand u),[],[]⟩

theorem start (none:w.cs=[]) : Placement u w (initial u) id ∧ Forest (grand u) (initial u) := by
  constructor
  · exact ⟨rfl,by simp [none],by simp [none],by simp [cuts,initial,none],by simp [none]⟩
  exact ⟨by simp [initial],by simp [initial,below],by simp [initial,below],by simp [initial]⟩


#print axioms start
#print axioms dirDrop
theorem nd_map {X Y : Type} {xs : List X} (p : xs.Nodup) {fn : X→Y}
    (inj : ∀i∈xs,∀j∈xs,fn i=fn j →i=j) : (xs.map fn).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.nodup_cons]
    rw [List.nodup_cons] at p
    refine ⟨?_,ih p.2 (fun i m j n=>inj i (List.mem_cons_of_mem _ m) j (List.mem_cons_of_mem _ n))⟩
    intro m
    obtain ⟨i,mi,eq⟩ := List.mem_map.mp m
    have e:=inj i (List.mem_cons_of_mem _ mi) a List.mem_cons_self eq
    exact p.1 (e ▸ mi)

theorem Placement.bound (p:Placement u w f label) (v:PortLedger.Forest g f)
    (nd:w.cs.Nodup) : w.cs.length≤2*g := by
  have sub : w.cs.map label ⊆cuts f:=by
    intro i m
    exact (p.reach i).mpr (List.mem_map.mp m)
  have h:=PortLedger.placed ⟨nd_map nd p.inj,sub⟩
  rw [List.length_map] at h
  exact Nat.le_trans h (PortLedger.forest_bound v)


#print axioms Placement.bound
end PortChart.Exit.Chronicle
