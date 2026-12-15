import PortAliasMask
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A full normalized shadow-price vault, preserving both tight and
slack cells of the actual current chart. -/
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

def Fixed (u : Input F P) (a : Alias) := ∀i∈ends (graph u),a.put i=i

theorem Fixed.back (p : Fixed u a) (m : i∈ends (graph u)) : a.get i=i :=
  (congrArg a.get (p i m).symm).trans (a.decode i)

theorem Indexed.fixedReal (p : Indexed (span u) g w) (even : u.m%2=0) :
    Fixed u (axis (span u) w) := by
  intro i m
  rw [graph,fullLabels u even,List.mem_range] at m
  exact p.fixed m

theorem Fixed.preserve (p : Fixed u a) (v : Vault sc u g w) : Keeps a g :=
  fun _ m=>p _ (v.grounded.part.mem_iff.mpr m)

theorem Fixed.cost (p : Fixed u a) (d : Keeps a g) (r : i∈ends (graph u)) :
    col (chart a g).rows (ledger a b w).p i=col g.rows w.p i := by
  simp only [col,d.rows,a.inverse,ledger,p.back r]

theorem Fixed.vault (p : Fixed u a) (b : Alias) (v : Vault sc u g w) :
    Vault sc u (chart a g) (ledger a b w) := by
  have d := p.preserve v
  refine ⟨d.grounded v.grounded,layout _ _ v.layout,topology _ _ v.top,?_,?_,?_,?_,?_,
    b.nodup.mpr v.unique,?_,?_,?_⟩
  · intro i m
    obtain ⟨k,mk,rfl⟩:=List.mem_map.mp m
    simpa only [ledger,b.decode] using v.strict _ mk
  · intro i m
    obtain ⟨k,mk,rfl⟩:=List.mem_map.mp m
    have old := v.secure k mk
    rw [gate a b mk]
    simp only [chart,matrix,ledger,b.decode,a.decode]
    refine ⟨old.1,?_⟩
    split
    next yes =>
      have pr := if_pos yes ▸ old.2
      intro j out hit
      exact (a.encode j).symm.trans (congrArg a.put (pr _ out hit))
    next no =>
      have pr := if_neg no ▸ old.2
      intro i out hit
      exact (a.encode i).symm.trans (congrArg a.put (pr _ out hit))
  · intro e m
    rw [p.cost d (bothEnds m).1,p.cost d (bothEnds m).2]
    exact v.ff _ m
  · intro i m
    obtain ⟨k,mk,rfl⟩:=List.mem_map.mp m
    rw [gate a b mk]
    simpa only [ledger,b.decode,a.decode] using v.due _ mk
  · intro i j hit
    change sep (ledger a b w).sets (ledger a b w).q (w.cs.map b.put) i j≤_
    rw [separation]
    exact v.dual _ _ hit
  · intro i mi j mj
    obtain ⟨k,mk,rfl⟩:=List.mem_map.mp mi
    obtain ⟨l,ml,rfl⟩:=List.mem_map.mp mj
    rw [gate a b ml]
    simpa only [inCut,b.put_eq] using v.own _ mk _ ml
  · intro i mi e m
    obtain ⟨k,mk,rfl⟩:=List.mem_map.mp mi
    simpa only [ledger,b.decode,p.back (bothEnds m).1,p.back (bothEnds m).2] using v.real _ mk _ m
  intro i mi j hit
  rw [d.axes,a.inverse]
  exact v.scope _ (b.inverse.mp mi) _ hit

theorem Fixed.residual (p : Fixed u a) (b : Alias) (seed : Residual sc u g w origin) :
    Residual sc u (chart a g) (ledger a b w) origin := by
  intro e m source
  obtain ⟨off,apart,cold,digits⟩:=seed _ m source
  refine ⟨?_,apart,?_,?_⟩
  · intro k mk
    change w.sets (b.get k) (a.get e.1)=false
    rw [p.back (bothEnds m).1]
    exact off _ (b.inverse.mp mk)
  · intro i
    change g.M (a.get i) (a.get e.2)=0
    rw [p.back (bothEnds m).2,cold]
  intro i on
  have h : i∈ends (graph u) := by rcases on with rfl|rfl; exact (bothEnds m).1; exact (bothEnds m).2
  simpa only [chart,ledger,p.back h] using digits _ on

#print axioms Fixed.vault
#print axioms Fixed.residual
end PortChart.Exit.Compact
