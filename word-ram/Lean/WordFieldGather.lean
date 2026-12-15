import WordFieldRank
import WordFieldNative
/-! Input-independent bounded-arity factor recipes: three guarded old
coordinates per destination axis suffice for both vectors. The target
buffers start as zero and are populated by one scatter over the new axes;
there is no reverse lookup per physical slot. -/
namespace WordField
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Sweeper
open WordOrbit.Address
open FiveStore (Op Store eval dense width)
open FiveStoreBudget (tick tick_spec adds forced run)
open PortOwnership (Owned Lift)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s z y : Frontline F P} {w : Books P}
  {name : Nat→Nat} {S T U : Store F} {i j r d top b n m c k : Nat}
  {es fs : List (Op F)}
namespace Gather
open ParityInsert (alpha external)
open ParityProjection (turn)
variable {q : Plan} {N high : Nat} {next : Nat→Nat}

inductive Shape where
  | empty
  | schur
  | project (row active : Bool)
  | born (row inside tip bud : Bool)

structure Job (A : Type) where
  dst : Nat
  shape : Shape
  first : A
  second : A
  pivot : A

def Job.map {A B : Type} (f : A→B) (j : Job A) : Job B :=
  ⟨j.dst,j.shape,f j.first,f j.second,f j.pivot⟩

def Job.value (j : Job F) : F×F :=
  let l:=j.first
  let r:=j.second
  let p:=j.pivot
  match j.shape with
  | .empty => (0,0)
  | .schur => (-l,r/p)
  | .project true e => (if e then -(l/p) else 0,r)
  | .project false e => (l,if e then -(r/p) else 0)
  | .born true h t d =>
    (if t then 1 else -(if h then l/p else 0),if d then -1 else if h then 0 else r)
  | .born false h t d =>
    (if t then 1 else -(if h then 0 else l),if d then -1 else if h then r/p else 0)

abbrev Cell := Nat×Nat
def logical (dst i : Nat) : Plan → Job Cell
  | .idle => ⟨dst,.empty,(i,i),(i,i),(i,i)⟩
  | .openAt d r => ⟨dst,.schur,(i,r),(d,i),(d,r)⟩
  | .project true d r e => ⟨dst,.project true (i=e),(e,r),(d,i),(d,r)⟩
  | .project false d r e => ⟨dst,.project false (i=e),(i,d),(r,e),(r,d)⟩
  | .attach true h r g t d => ⟨dst,.born true (h i) (i=t) (i=d),(i,r),(g,i),(g,r)⟩
  | .attach false h r g t d => ⟨dst,.born false (h i) (i=t) (i=d),(i,g),(r,i),(r,g)⟩

theorem formula (M : Matrix F) (q : Plan) (dst i : Nat) :
    ((logical dst i q).map (fun x=>M x.1 x.2)).value=((factors M q).1 i,(factors M q).2 i) := by
  cases q with
  | idle | openAt => rfl
  | project row d r e => cases row <;> simp [logical,Job.map,Job.value,factors]
  | attach row h r g t d =>
    cases row <;> simp [logical,Job.map,Job.value,factors,wrap,alpha,external,turn]

abbrev Pin := Option Cell
def pin (f : Nat→Option Nat) (p : Cell) : Pin := do
  let i ← f p.1
  let j ← f p.2
  return (i,j)

def pull (S : Store F) : Pin→F
  | Option.none => 0
  | some (i,j) => eval S i j

def Valid (N : Nat) : Pin→Prop
  | Option.none => True
  | some (i,j) => i<N ∧ j<N

def Directory (s : Frontline F P) (name : Nat→Nat) (f : Nat→Option Nat) :=
  ∀ i,f i=if i∈s.desk.shelf.axes then some (name i) else none

variable {f : Nat→Option Nat}

theorem pinSpec (v : s.desk.shelf.Sparse) (h : Model s name top S)
    (dir : Directory s name f) (low : top≤N) (p : Cell) :
    Valid N (pin f p) ∧ pull S (pin f p)=s.desk.shelf.M p.1 p.2 := by
  obtain ⟨i,j⟩:=p
  unfold Directory at dir
  simp only [pin,dir]
  by_cases mi : i∈s.desk.shelf.axes
  · rw [ite_eq_left mi]
    by_cases mj : j∈s.desk.shelf.axes
    · rw [ite_eq_left mj]
      exact ⟨⟨Nat.lt_of_lt_of_le (h.lt i mi) low,Nat.lt_of_lt_of_le (h.lt j mj) low⟩,
        (h.eq i mi j mj).symm⟩
    rw [ite_eq_right mj]
    exact ⟨True.intro,Eq.symm (Classical.byContradiction fun nz =>
      mj (List.mem_append_right _ (v.2 _ _ nz).2))⟩
  rw [ite_eq_right mi]
  exact ⟨True.intro,Eq.symm (Classical.byContradiction fun nz =>
    mi (List.mem_append_left _ (v.2 _ _ nz).1))⟩

def packet (z : Frontline F P) (next : Nat→Nat) (f : Nat→Option Nat) (q : Plan) :=
  z.desk.shelf.axes.map (fun i=>(logical (next i) i q).map (pin f))

def paint (S : Store F) (xs : List (Job Pin)) : Nat → F×F :=
  xs.foldr (fun a buf k=>if a.dst=k then (a.map (pull S)).value else buf k) (fun _=>(0,0))

def Good (N : Nat) (a : Job Pin) :=
  a.dst<N ∧ Valid N a.first ∧ Valid N a.second ∧ Valid N a.pivot

theorem dst (d i : Nat) (q : Plan) : (logical d i q).dst=d := by
  cases q with
  | idle | openAt => rfl
  | project row | attach row => cases row <;> rfl

theorem ready (v : s.desk.shelf.Sparse) (h : Model s name top S)
    (dir : Directory s name f) (low : top≤N) (a : Indexed z next high) (sz : high≤N)
    (q : Plan) : ∀ t∈packet z next f q,Good N t := by
  intro t m
  obtain ⟨i,mi,rfl⟩:=List.mem_map.mp m
  refine ⟨?_,(pinSpec v h dir low _).1,(pinSpec v h dir low _).1,(pinSpec v h dir low _).1⟩
  rw [Job.map];dsimp only;rw [dst];exact Nat.lt_of_lt_of_le (a.lt _ mi) sz

theorem exactPaint (v : s.desk.shelf.Sparse) (h : Model s name top S)
    (dir : Directory s name f) (q : Plan) (z : Frontline F P) (next : Nat→Nat) (k : Nat) :
    paint S (packet z next f q) k =
      (scatter z next (factors s.desk.shelf.M q).1 k,scatter z next (factors s.desk.shelf.M q).2 k) := by
  have job (i : Nat) :
      (((logical (next i) i q).map (pin f)).map (pull S)).value=
        ((factors s.desk.shelf.M q).1 i,(factors s.desk.shelf.M q).2 i) := by
    rw [←formula s.desk.shelf.M q (next i) i]
    simp only [Job.map,fun p=>(pinSpec v h dir (Nat.le_refl top) p).2]
  unfold paint packet scatter
  induction z.desk.shelf.axes with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons,List.foldr_cons,List.find?_cons,job]
    have d : ((logical (next i) i q).map (pin f)).dst=next i:=dst _ _ _
    simp only [d]
    by_cases e : next i=k <;> simp [e,ih]

#print axioms ready
#print axioms exactPaint
end Gather
end WordField
