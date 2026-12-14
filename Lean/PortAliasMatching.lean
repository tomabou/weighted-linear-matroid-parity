import PortAliasStart
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Every competing BR4 matching pulls back to a competing matching
on the original vertices, with exactly the same positive-cut exits. -/
namespace PortChart.Exit.Compact
open Lean.Grind ParityCode ParityLayout ParityBud ForestLine.Executable
open PortController (fullLabels span)
open SinglePortStart
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {F P : Type} {n i j k : Nat} {g : ForestLine.Executable.Shelf F} {w : Books P}

open Reopen
variable {a b : Alias} {x y l : Nat} {L K : List Nat}

open ParityPrice (Lex)
open PortController (grand totalColumns)
open ParityPivotDual (col)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

variable {u : Input F P} {sc : Scalars P} {s : Frontline F P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {origin : Lex P}
  {h₀ : Harvest F P} {e : Nat×Nat}


open Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
open ForestLine (Touch)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]


open ParityBR (Graph Match Unique)
open ParityBRUnique (holes)
variable {G D : Graph Nat} {m : Nat→Nat} {U V : Nat→Prop} {r t : Desk F P}

def Alias.rev (a : Alias) : Alias := ⟨a.get,a.put,a.encode,a.decode⟩

structure Copy (a : Alias) (G D : Graph Nat) : Prop where
  edge : ∀i j,D.edge (a.put i) (a.put j) ↔ G.edge i j
  pos : ∀q,D.pos q ↔ G.pos (fun i=>q (a.put i))

theorem Copy.rev (c : Copy a G D) : Copy a.rev D G where
  edge i j := by simpa only [a.encode,Alias.rev] using (c.edge (a.get i) (a.get j)).symm
  pos p := by
    rw [c.pos];simp only [Alias.rev,a.decode]

def route (a : Alias) (m : Nat→Nat) (i : Nat) := a.put (m (a.get i))

theorem Copy.matching (c : Copy a G D) (p : ∀i,V (a.put i) ↔ U i) (f : Match G U m) :
    Match D V (route a m) := by
  have e (j : Nat) : V j ↔ U (a.get j) := by simpa only [a.encode] using p (a.get j)
  constructor
  · intro j live
    exact (p _).mpr (f.maps _ ((e _).mp live))
  · intro j live
    simp only [route,a.decode,f.inv _ ((e _).mp live),a.encode]
  · intro j live ne
    exact f.non _ ((e _).mp live) (by simpa only [route,a.decode] using congrArg a.get ne)
  · intro j live
    have h := (c.edge _ _).mpr (f.edge _ ((e _).mp live))
    simpa only [route,a.encode] using h
  intro q pos i j li lj
  apply a.get_eq.mp
  refine f.tight _ ((c.pos _).mp pos) _ _ ⟨(e _).mp li.1,?_,li.2.2⟩ ⟨(e _).mp lj.1,?_,lj.2.2⟩
  · simpa only [a.encode] using li.2.1
  simpa only [a.encode] using lj.2.1

theorem Copy.unique (c : Copy a G D) (p : ∀i,V (a.put i) ↔ U i) (f : Unique G U) :
    Unique D V := by
  obtain ⟨m,good,one⟩:=f
  refine ⟨_,c.matching p good,?_⟩
  intro alt g i v
  have back (j : Nat) : U (a.rev.put j) ↔ V j := by
    simpa only [Alias.rev,a.encode] using (p (a.get j)).symm
  have e := one _ (c.rev.matching back g) _ ((back i).mpr v)
  simpa only [route,Alias.rev,a.encode] using congrArg a.put e

theorem wires (a b : Alias) (w : Books P) (h : t.shelf=chart a r.shelf) :
    Copy a (w.wires r) ((ledger a b w).wires t) := by
  constructor
  · intro i j
    change (Touch t.shelf.M (a.put i) (a.put j) ∧
      sep (ledger a b w).sets (ledger a b w).q (w.cs.map b.put) (a.put i) (a.put j)=
        (ledger a b w).p (a.put i)+(ledger a b w).p (a.put j)) ↔ _
    rw [h,separation]
    simp only [chart,matrix,ledger,a.decode,Books.wires,Touch]
  intro q
  constructor
  · rintro ⟨k,mk,lt,rfl⟩
    exact ⟨b.get k,b.inverse.mp mk,lt,by simp only [ledger,a.decode]⟩
  rintro ⟨k,mk,lt,eq⟩
  refine ⟨b.put k,b.mem.mpr mk,?_,?_⟩
  · simpa only [ledger,b.decode] using lt
  funext j
  simpa only [ledger,b.decode,a.encode] using congrFun eq (a.get j)

theorem Copy.holes (c : Copy a G D) (f : Unique G (holes L x)) :
    Unique D (holes (L.map a.put) (a.put x)) :=
  c.unique (U:=ParityBRUnique.holes L x) (V:=ParityBRUnique.holes (L.map a.put) (a.put x))
    (by intro i;simp only [ParityBRUnique.holes,a.mem,ne_eq,a.put_eq]) f

#print axioms Copy.holes
#print axioms wires
end PortChart.Exit.Compact
