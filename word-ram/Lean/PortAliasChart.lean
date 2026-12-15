import PortAliasLayout
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortChart.Exit.Compact
open Lean.Grind ParityCode ParityLayout ParityBud ForestLine.Executable
open PortController (fullLabels span)
open SinglePortStart
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {F P : Type} {n i j k : Nat} {g : ForestLine.Executable.Shelf F} {w : Books P}

open Reopen
variable {a b : Alias} {x y l : Nat} {L K : List Nat}

def matrix (a : Alias) (M : Nat→Nat→F) (i j : Nat) := M (a.get i) (a.get j)

def chart (a : Alias) (g : ForestLine.Executable.Shelf F) : ForestLine.Executable.Shelf F :=
  ⟨g.B,g.N,g.D.map a.put,g.E.map a.put,matrix a g.M,matrix a g.K⟩

def ledger (a b : Alias) (w : Books P) : Books P where
  cs := w.cs.map b.put
  link d := if b.get d∈w.cs then
    (a.put (w.link (b.get d)).1,a.put (w.link (b.get d)).2) else (0,0)
  sets d h := w.sets (b.get d) (a.get h)
  q d := w.q (b.get d)
  p h := w.p (a.get h)

def paths (a b : Alias) (routes : Nat→List Nat) (k : Nat) :=
  (routes (b.get k)).map a.put

def pages (a b : Alias) (storage : Nat→Nat→List Nat) (k i : Nat) :=
  (storage (b.get k) (a.get i)).map a.put

theorem gate (a b : Alias) (mk : k∈w.cs) :
    (ledger a b w).link (b.put k)=(a.put (w.link k).1,a.put (w.link k).2) := by
  simp [ledger,b.decode,mk]

theorem bud_eq (a b : Alias) (mk : k∈w.cs) :
    bud (ledger a b w) (b.put k)=a.put (bud w k) := by
  rw [bud,gate a b mk,bud]
  simp only [ledger,b.decode,a.decode];split <;>rfl

theorem tip_eq (a b : Alias) (mk : k∈w.cs) :
    tip (ledger a b w) (b.put k)=a.put (tip w k) := by
  rw [tip,gate a b mk,tip]
  simp only [ledger,b.decode,a.decode];split <;>rfl

theorem pairAxis (a b : Alias) (w : Books P) :
    (ledger a b w).ds=w.ds.map (fun u=>(a.put u.1,a.put u.2)) := by
  change (w.cs.map b.put).map (ledger a b w).link=(w.cs.map w.link).map _
  rw [List.map_map,List.map_map]
  exact List.map_inj_left.mpr fun _ m=>gate a b m

theorem layout (a b : Alias) (v : g.Layout w.ds) :
    (chart a g).Layout (ledger a b w).ds := by
  rw [pairAxis]
  constructor <;> simp only [chart,v.1,v.2,dr,dc,List.map_map] <;> rfl

def Keeps (a : Alias) (g : ForestLine.Executable.Shelf F) :=
  ∀ i∈g.B++g.N,a.put i=i

theorem Keeps.B (h : Keeps a g) (m : i∈g.B) : a.get i=i :=
  (congrArg a.get (h i (List.mem_append_left _ m)).symm).trans (a.decode i)

theorem Keeps.N (h : Keeps a g) (m : i∈g.N) : a.get i=i :=
  (congrArg a.get (h i (List.mem_append_right _ m)).symm).trans (a.decode i)

theorem Keeps.rows (h : Keeps a g) : (chart a g).rows=g.rows.map a.put := by
  change g.B++g.D.map _=(g.B++g.D).map _
  rw [List.map_append,List.map_congr_left (g:=id) (fun i m=>h i (List.mem_append_left _ m)),List.map_id]

theorem Keeps.cols (h : Keeps a g) : (chart a g).cols=g.cols.map a.put := by
  change g.N++g.E.map _=(g.N++g.E).map _
  rw [List.map_append,List.map_congr_left (g:=id) (fun i m=>h i (List.mem_append_right _ m)),List.map_id]

theorem Keeps.axes (h : Keeps a g) : (chart a g).axes=g.axes.map a.put := by
  change (chart a g).rows++(chart a g).cols=(g.rows++g.cols).map a.put
  rw [h.rows,h.cols,List.map_append]

namespace Indexed
variable (h : Indexed n g w)
include h

theorem preserves : Keeps (axis n w) g :=
  fun _ m=>h.fixed (List.mem_range.mp (h.real.mem_iff.mpr m))

theorem card (m : k<w.cs.length) :
    (ledger (axis n w) (cut w) w).link k=(n+2*k,n+2*k+1) := by
  have p := h.recoverCut m
  have e := gate (axis n w) (cut w) p
  rw [(h.links p).1,(h.links p).2,(cut w).encode] at e
  exact e

theorem blank (m : w.cs.length≤k) :
    (ledger (axis n w) (cut w) w).link k=(0,0) := by
  have ne : (cut w).get k∉w.cs := by rw [←h.cutSmall,(cut w).encode];omega
  exact if_neg ne

theorem compressed : Indexed n (chart (axis n w) g) (ledger (axis n w) (cut w) w) :=
  ⟨h.real,Compact.layout _ _ h.layout,by rw [h.preserves.axes];exact (Alias.nodup _).mpr h.disjoint,
    (Alias.nodup _).mpr h.keys⟩

theorem dense :
    (chart (axis n w) g).axes.Perm (List.range (capacity n w)) ∧
      (ledger (axis n w) (cut w) w).cs=List.range w.cs.length := by
  refine ⟨?_,Alias.first h.keys⟩
  rw [h.preserves.axes,←count,←Alias.first h.nd]
  exact h.all.symm.map _

end Indexed
#print axioms Indexed.card
#print axioms Indexed.compressed
#print axioms Indexed.dense
end PortChart.Exit.Compact
