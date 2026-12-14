import PortAliasChart
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The compact chart preserves both the solved dummy system and the
actual Schur complement, not merely its nonzero pattern. -/
namespace PortChart.Exit.Compact
open Lean.Grind ParityCode ParityLayout ParityBud ForestLine.Executable
open PortController (fullLabels span)
open SinglePortStart
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {F P : Type} {n i j k : Nat} {g : ForestLine.Executable.Shelf F} {w : Books P}

open Reopen
variable {a b : Alias} {x y l : Nat} {L K : List Nat}

open ParityBridge (Represents mv sch lin congr_lin)
open PortPivot (normalized)
variable {R : Type} {A : R→Nat→F} {rs : List R} {M T : Nat→Nat→F} [Field F]

theorem free (a : Alias) (h : ParityRank.Free M L K) :
    ParityRank.Free (matrix a M) (L.map a.put) (K.map a.put) := by
  intro c vanish j mj
  obtain ⟨i,mi,rfl⟩:=List.mem_map.mp mj
  apply h (fun y=>c (a.put y)) _ i mi
  intro y my
  have d:=vanish (a.put y) (a.mem.mpr my)
  simpa only [ParityRank.dot,matrix,List.map_map,Function.comp_def,a.decode] using d

theorem mvKey (a : Alias) (M T : Nat→Nat→F) (L : List Nat) (i j : Nat) :
    mv (matrix a M) (L.map a.put) (fun z=>matrix a T z j) i =
    mv M L (fun z=>T z (a.get j)) (a.get i) := by
  simp only [mv,lin,List.map_map,Function.comp_def,matrix,a.decode]

theorem schur (a : Alias) (M T : Nat→Nat→F) (L : List Nat) (i j : Nat) :
    sch (matrix a M) (matrix a T) (L.map a.put) i j = sch M T L (a.get i) (a.get j) := by
  rw [sch,mvKey,sch]
  rfl

theorem Keeps.table (h : Keeps a g) (v : Represents A rs g.B g.N g.D g.E g.M g.K) :
    let d := chart a g
    Represents A rs d.B d.N d.D d.E d.M d.K := by
  refine ⟨free a v.pivot,?_,?_⟩
  · intro i mi j mj
    obtain ⟨x,mx,rfl⟩:=List.mem_map.mp mi
    change mv (matrix a g.M) (g.E.map a.put) (fun z=>matrix a g.K z j) (a.put x) =
      matrix a g.M (a.put x) j
    rw [mvKey,matrix,a.decode,h.N mj,v.solve _ mx _ mj]
  intro r mr j mj
  refine Eq.trans ?_ (v.real r mr j mj)
  apply congr_lin
  intro i mi
  change A r i * sch (matrix a g.M) (matrix a g.K) (g.E.map a.put) i j=
    A r i * sch g.M g.K g.E i j
  rw [schur,h.B mi,h.N mj]

theorem Keeps.sparse (h : Keeps a g) (s : g.Sparse) : (chart a g).Sparse := by
  constructor
  · rw [h.axes];exact a.nodup.mpr s.1
  intro i j ne
  rw [h.rows,h.cols,a.inverse,a.inverse]
  exact s.2 _ _ ne

theorem Keeps.grounded (h : Keeps a g) (v : g.Grounded A rs L) :
    (chart a g).Grounded A rs L :=
  ⟨v.part,v.real,h.table v.table,h.sparse v.sparse⟩

#print axioms Keeps.grounded
end PortChart.Exit.Compact
