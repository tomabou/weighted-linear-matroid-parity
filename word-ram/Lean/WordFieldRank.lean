import WordFieldJump
/-! Logical rank recipes for both orientations of dummy creation,
the two possible direct-parent projections, and opening a Schur pair.
Only old-table entries are used. -/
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
open ParityInsert (border external alpha)
open ParityProjection (perform turn)
open ParityBud (schur)
abbrev Matrix (F : Type) := Nat→Nat→F
abbrev Pair (F : Type) := (Nat→F) × (Nat→F)

inductive Plan where
  | idle
  | openAt (d r : Nat)
  | project (row : Bool) (d r target : Nat)
  | attach (row : Bool) (mask : Nat→Bool) (r g t d : Nat)

def wrap (t d : Nat) (L R : Nat→F) : Pair F :=
  (fun i=>if i=t then 1 else -L i,fun j=>if j=d then -1 else R j)

def factors (M : Matrix F) : Plan → Pair F
  | .idle => (fun _=>0,fun _=>0)
  | .openAt d r => (fun i=>-M i r,fun j=>M d j / M d r)
  | .project true d r e => (fun i=>if i=e then -(M e r / M d r) else 0,M d)
  | .project false d r e => (fun i=>M i d,fun j=>if j=e then -(M r e / M r d) else 0)
  | .attach true h r g t d => wrap t d (alpha h (turn M) r g) (external h (turn M) g)
  | .attach false h r g t d => wrap t d (external h M g) (alpha h M r g)

def update (M : Matrix F) (p : Plan) (i j : Nat) :=
  M i j + (factors M p).1 i * (factors M p).2 j

theorem idle (M : Matrix F) : M=update M .idle := by
  funext i j
  simp only [update,factors,Semiring.zero_mul,AddCommMonoid.add_zero]

theorem openAt (M : Matrix F) (d r : Nat) : schur M d r=update M (.openAt d r) := by
  funext i j
  simp only [schur,update,factors]
  grind

theorem project (M : Matrix F) (p : ParityProjection.Op Nat) :
    perform M p=update M (.project p.row p.d p.r p.y) := by
  funext i j
  cases side : p.row <;> simp only [perform,turn,ParityProjection.col,side,update,factors,
    Bool.false_eq_true,ite_false,ite_true] <;> split <;> grind

variable {A : Shelf F} {C : Clip} {t : Nat}

theorem borderEq (v : A.Sparse) (ht : t∉A.axes) (hd : d∉A.axes) (L R : Nat→F) (i j : Nat) :
    border A.M t d L R i j=A.M i j+(wrap t d L R).1 i*(wrap t d L R).2 j := by
  have vr : A.M t j=0 := Classical.byContradiction fun e=>
    ht (List.mem_append_left _ (v.2 _ _ e).1)
  have vc : A.M i d=0 := Classical.byContradiction fun e=>
    hd (List.mem_append_right _ (v.2 _ _ e).2)
  simp only [border,wrap];split <;> split <;> grind

def birth (A : Shelf F) (C : Clip) :=
  match C.stem with
  | Option.none => Plan.idle
  | some p =>
    if p∈A.rows then .attach false C.inside p C.gate C.tip C.bud
    else .attach true C.inside p C.gate C.bud C.tip

theorem born (v : A.Sparse) (f : A.Fresh C) :
    (A.applyClip C).M=update A.M (birth A C) := by
  unfold Shelf.applyClip birth
  cases C.stem with
  | none => exact idle _
  | some p =>
    dsimp only
    split
    · funext i j;exact borderEq v f.1 f.2.1 _ _ i j
    funext i j;exact borderEq v f.2.1 f.1 _ _ i j

structure Change (s z : Frontline F P) (p : Plan) (lost : List Nat) : Prop where
  keeps : Keeps s z lost
  eq : ∀i,live z i→∀j,live z j→z.desk.shelf.M i j=update s.desk.shelf.M p i j

def program (s z : Frontline F P) (name next : Nat→Nat) (p : Plan) (lost : List Nat) :=
  let R:=factors s.desk.shelf.M p
  [installRank z next R.1 R.2]++detach F (lost.map name)

theorem Change.execute {next : Nat→Nat} {high : Nat} {p : Plan} {lost : List Nat}
    (c : Change s z p lost) (h : Model s name top S) (v : s.desk.shelf.Sparse)
    (a : Agree s z name next top high) (b : Nat) :
    ∃ T,Counted b S T (program s z name next p lost) (1+2*lost.length) 0 ∧
      Model z next high T :=
  jump h v a c.keeps (u₁:=(factors s.desk.shelf.M p).1) (v₁:=(factors s.desk.shelf.M p).2) c.eq b

#print axioms born
#print axioms project
#print axioms Change.execute
end WordField
