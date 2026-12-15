import PortChartGaugeSignedNames

/-! Direct signed chamber naming from a station. No requirement that a marked entrance equal its bud. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

open Heritage (Child)
namespace Names
namespace Mixed
variable {D : Nat} 
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable (base : Station sc u s w) (even : u.m%2=0)
    (fork : Fork base.armed.ready.live.family x y c)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) (stem : s.desk.s.before c=some r)

variable (cab : Cabinet s w) (corr : Corresponds u s.desk)
include base even

omit [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem physical (real : 2*i∈ends (graph u)) :
    2*i∈s.desk.shelf.axes ∧ i∈List.range (grand u) := by
  refine ⟨Desk.realAxis (base.armed.ready.table.part.subset real),?_⟩
  rw [graph,PortController.fullLabels u even,←PortController.totalColumns u even,
    List.mem_range] at real
  rw [List.mem_range]
  omega

include fork fr stem cab corr

omit fork in
theorem marked (j : Nat)
    (cj : Child (w.folder s.desk c t b) j (Desk.spare w.cs)) :
    let v := w.folder s.desk c t b
    ∃D∈c.keys s.desk.s.g.block,
      name s w D=2*j+1 ∧ s.mark D=some (bud v j) ∧
      ∀ i,(Ground u v (Desk.spare w.cs) i ∧ s.desk.s.owner i=D)↔Ground u v j i := by
  obtain ⟨mj,D,on,flag⟩ := (Signed.bornChild base cab fr stem).mp cj
  obtain ⟨l,ml,eq,_,mask⟩ := Signed.markTop base flag
  have same := distinct base ml mj eq
  subst l
  refine ⟨D,on,?_,?_,?_⟩
  · simp only [name,flag,found base mj]
  · rw [retainedBud (s:=s) mj]
    exact flag
  intro i
  have read := (folderOld (a:=s.desk) (c:=c) (t:=t) (b:=b) mj).1
  constructor
  · rintro ⟨⟨real,_⟩,owner⟩
    obtain ⟨axis,m⟩ := physical base even real
    rw [corr.owner i m] at owner
    refine ⟨real,?_⟩
    rw [read]
    exact (mask _ axis).mpr ⟨owner,Signed.realNotMarked base flag real⟩
  rintro ⟨real,active⟩
  obtain ⟨axis,m⟩ := physical base even real
  refine ⟨⟨real,cj.below _ active⟩,?_⟩
  rw [read] at active
  exact (corr.owner _ m).trans ((mask _ axis).mp active).1

theorem plain (l : Nat)
    (cl : Plain u (w.folder s.desk c t b) (Desk.spare w.cs) l) :
    let v := w.folder s.desk c t b
    ∃D∈c.keys s.desk.s.g.block,
      name s w D=2*l ∧ s.mark D=none ∧ s.desk.s.gate D=point l (!(parity s l)) ∧
      ∀ i,(Ground u v (Desk.spare w.cs) i ∧ s.desk.s.owner i=D)↔i=l := by
  obtain ⟨gr,off⟩ := (Signed.bornPlain base cab fr stem).mp cl
  obtain ⟨axis,live⟩ := physical base even gr.1
  have active := gr.2
  rw [(bornData (w:=w) fr stem).1,area,decide_eq_true_eq] at active
  let D := s.desk.s.g.block (2*l)
  have joined : D∈c.keys s.desk.s.g.block :=
    (active.resolve_left ((ForestLine.Executable.Shelf.freed fr axis).1)).2
  have pair := plainGate base even fork stem joined off
  have num : s.desk.s.gate D/2=l := by
    have := (pair _ axis).mp rfl
    change 2*l/2=s.desk.s.gate D/2 at this
    omega
  refine ⟨D,joined,?_,off,?_,?_⟩
  · simp only [name,show s.mark D=none from off,num]
  · change s.desk.s.gate D=point l (!(decide (s.desk.s.gate D≠2*l)))
    by_cases e : s.desk.s.gate D=2*l
    · simp [e,point]
    have f : s.desk.s.gate D=2*l+1 := by omega
    simp [point,f]
  intro i
  constructor
  · rintro ⟨⟨real,_⟩,owner⟩
    obtain ⟨axisI,m⟩ := physical base even real
    rw [corr.owner i m] at owner
    have eq := (pair _ axisI).mp owner
    rw [num] at eq
    omega
  rintro rfl
  exact ⟨gr,corr.owner _ live⟩

end Mixed
variable {D : Nat} 
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable (base : Station sc u s w) (even : u.m%2=0)
    (fork : Fork base.armed.ready.live.family x y c)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) (stem : s.desk.s.before c=some r)

variable (cab : Cabinet s w) (corr : Corresponds u s.desk)
include base even fork fr stem cab corr

def signedBuild : SignedNameMap u s (w.folder s.desk c t b) (Desk.spare w.cs) c where
  name := name s w
  invert := invert s w
  parity := parity s
  back := fun _ m=>Mixed.back base even fork stem m
  marked := Mixed.marked base even fr stem cab corr
  plain := Mixed.plain base even fork fr stem cab corr

theorem existsSignedName : Nonempty (SignedNameMap u s (w.folder s.desk c t b) (Desk.spare w.cs) c) :=
  ⟨signedBuild base even fork fr stem cab corr⟩

#print axioms Mixed.marked
#print axioms Mixed.plain
#print axioms existsSignedName
end Names
end Gauge
end Reopen
end Exit
end PortChart

