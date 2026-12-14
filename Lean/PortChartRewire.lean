import PortChartFrames

/-! On the fresh mask scale, all current support edges and all
positive-cut tests on live coordinates are identical. The new gate
coordinates enter only after the unique old matching is fixed. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

open ParityBR (Match)
namespace Books

variable (w : Books P)

theorem zonesPop (sub : L ⊆ a.shelf.axes) (k : Nat) :
    pop (w.zones a.vacant k) L = pop (w.sets k) L := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    rw [pop,pop,w.oldZone (a:=a) (sub List.mem_cons_self) k,
      ih (fun _ m => sub (List.mem_cons_of_mem _ m))]

variable [IntModule P] [LE P]

omit [LE P] in
theorem zonesSep (l : i ∈ a.shelf.axes) (r : j ∈ a.shelf.axes) :
    sep (w.zones a.vacant) w.q w.cs i j = sep w.sets w.q w.cs i j := by
  generalize w.cs = cs
  induction cs with
  | nil => rfl
  | cons k l' ih => rw [sep,sep,w.oldZone (a:=a) l,w.oldZone (a:=a) r,ih]

variable [Field F]
def reservedGraph (a : Desk F P) : ParityBR.Graph Nat where
  edge := (w.wires a).edge
  pos H := ∃ k ∈ w.cs, 0 < w.q k ∧ H = (fun i => w.zones a.vacant k i = true)

theorem sameMatching (sub : L ⊆ a.shelf.axes) (m : Nat → Nat) :
    Match (w.wires a) (fun i => i ∈ L) m ↔ Match (w.reservedGraph a) (fun i => i ∈ L) m := by
  constructor
  · intro z
    refine ⟨z.maps,z.inv,z.non,z.edge,?_⟩
    rintro _ ⟨k,v,pos,rfl⟩ i j ⟨li,ci,mi⟩ ⟨lj,cj,mj⟩
    rw [w.oldZone (a:=a) (sub li)] at ci
    rw [w.oldZone (a:=a) (sub lj)] at cj
    change w.zones a.vacant k (m i) ≠ true at mi
    change w.zones a.vacant k (m j) ≠ true at mj
    rw [w.oldZone (a:=a) (sub (z.maps _ li))] at mi
    rw [w.oldZone (a:=a) (sub (z.maps _ lj))] at mj
    exact z.tight _ ⟨k,v,pos,rfl⟩ i j ⟨li,ci,mi⟩ ⟨lj,cj,mj⟩
  intro z
  refine ⟨z.maps,z.inv,z.non,z.edge,?_⟩
  rintro _ ⟨k,v,pos,rfl⟩ i j ⟨li,ci,mi⟩ ⟨lj,cj,mj⟩
  rw [←w.oldZone (a:=a) (sub li)] at ci
  rw [←w.oldZone (a:=a) (sub lj)] at cj
  change w.sets k (m i) ≠ true at mi
  change w.sets k (m j) ≠ true at mj
  rw [←w.oldZone (a:=a) (sub (z.maps _ li))] at mi
  rw [←w.oldZone (a:=a) (sub (z.maps _ lj))] at mj
  exact z.tight _ ⟨k,v,pos,rfl⟩ i j ⟨li,ci,mi⟩ ⟨lj,cj,mj⟩

theorem sameUnique (sub : L ⊆ a.shelf.axes)
    (one : ParityBR.Unique (w.wires a) (fun i => i ∈ L)) :
    ParityBR.Unique (w.reservedGraph a) (fun i => i ∈ L) := by
  obtain ⟨m,f,un⟩ := one
  exact ⟨m,(w.sameMatching (a:=a) sub m).mp f,fun n t => un n ((w.sameMatching (a:=a) sub n).mpr t)⟩

variable [DecidableEq P]

theorem supportEq (sp : a.shelf.Sparse) (L : List Nat) (i j : Nat) :
    let b := w.patch a L
    ParityNonzero.edge b.M b.beforeRows b.beforeCols i j ↔ Touch a.shelf.M i j := by
  have rows : a.shelf.rows.Perm (w.patch a L).beforeRows :=
    (swapOrder a.shelf.D L).append_left _
  have cols : a.shelf.cols.Perm (w.patch a L).beforeCols :=
    (swapOrder a.shelf.E L).append_left _
  exact ⟨fun e => e.imp (fun l => l.2.2) (fun r => r.2.2),
    fun e => e.imp (fun l => ⟨rows.mem_iff.mp (sp.2 _ _ l).1,cols.mem_iff.mp (sp.2 _ _ l).2,l⟩)
      (fun r => ⟨rows.mem_iff.mp (sp.2 _ _ r).1,cols.mem_iff.mp (sp.2 _ _ r).2,r⟩)⟩

#print axioms zonesPop
#print axioms zonesSep
#print axioms sameMatching
#print axioms sameUnique
#print axioms supportEq
end Books

variable [IntModule P] [LE P] [DecidableLE P] [Field F] [DecidableEq P] {sc : Scalars P}

namespace Escrow

def nextDual (e : Escrow sc u a mark w) (sp : a.shelf.Sparse) (L : List Nat) :
    let b := w.patch a L
    ParityTight.Dual (w.reservedGraph a) (ParityNonzero.edge b.M b.beforeRows b.beforeCols)
      Nat (Lex P) := by
  refine ⟨w.p,w.zones a.vacant,w.q,w.cs,e.ledger.nonneg,?_,?_,fun _ => Iff.rfl⟩
  · intro i j z
    have m := (w.supportEq sp L i j).mp z
    obtain ⟨l,r⟩ := ForestLine.Executable.Shelf.places sp m
    rw [w.zonesSep (a:=a) l r]
    exact e.support.feasible _ _ m
  intro i j
  have qs := w.supportEq sp L i j
  dsimp only at qs
  rw [qs]
  change (Touch a.shelf.M i j ∧ sep w.sets w.q w.cs i j = w.p i+w.p j) ↔ _
  by_cases t : Touch a.shelf.M i j
  · obtain ⟨l,r⟩ := ForestLine.Executable.Shelf.places sp t
    rw [w.zonesSep (a:=a) l r]
  simp [t]

omit [DecidableEq P] in
theorem billed (e : Escrow sc u a mark w) (m : k ∈ w.retained L) :
    let g := w.namesGate a.vacant L k
    sep (w.zones a.vacant) w.q w.cs g.row g.col = w.p g.row + w.p g.col := by
  have mk := ((w.retainedAt L).mp m).1
  have card := e.ownerAt L mk
  have pair := e.unvisited m
  have val := sepAt (q:=w.q) (k:=k) e.unique (fun _ v => splitKey card v)
  rw [ite_eq_left mk,pair.1,pair.2] at val
  intro g
  unfold g
  rw [pair.1,pair.2,val,e.due _ mk]

omit [DecidableLE P] in
theorem relabel [DecidableEq F] (w : Books P)
    (g : a.shelf.Grounded (normalized u) u.rows (ends (graph u))) (L : List Nat) :
    let b := w.patch a L
    Represents (normalized u) u.rows b.B b.N (b.D++b.U) (b.E++b.W) b.M b.K :=
  ParityInsert.permute g.table (swapOrder _ _) (swapOrder _ _)

#print axioms billed
#print axioms relabel
end Escrow
end PortChart.Exit
