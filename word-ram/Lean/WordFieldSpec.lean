import WordFieldOpenRun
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
namespace Gate
/-! Native lane selector. For the opposite orientation both factors
may carry the opposite sign; only the product acts on the dictionary. -/
structure Spec where
  rev : Bool
  border : Bool
  row : Nat
  col : Nat
  tip : Nat
  bud : Nat
  lhs : Nat→Bool
  rhs : Nat→Bool

def spec : Plan→Spec
  | .idle => ⟨false,false,0,0,0,0,fun _=>true,fun _=>false⟩
  | .openAt d r => ⟨false,false,d,r,0,0,fun _=>false,fun _=>true⟩
  | .project true d r e => ⟨true,false,d,r,0,0,fun i=>decide (i=e),fun _=>false⟩
  | .project false d r e => ⟨false,false,r,d,0,0,fun _=>false,fun i=>decide (i=e)⟩
  | .attach true h r g t d => ⟨true,true,g,r,t,d,h,h⟩
  | .attach false h r g t d => ⟨false,true,r,g,t,d,h,h⟩

def Spec.L (J : Spec) (M : Matrix F) := left M J.lhs J.rev J.border J.row J.col J.tip
def Spec.R (J : Spec) (M : Matrix F) := right M J.rhs J.rev J.border J.row J.col J.bud

open ParityProjection (turn)
open ParityInsert (alpha external)
theorem unit (q : Plan) (M : Matrix F) (i j : Nat) :
    (spec q).L M i*(spec q).R M j=(factors M q).1 i*(factors M q).2 j := by
  cases q with
  | idle | openAt =>
    simp [spec,Spec.L,Spec.R,left,right,StencilClipGate.mask,StencilPivotScalar.raw,
      factors,Field.div_eq_mul_inv,Semiring.zero_mul]
  | project row d r e =>
    cases row <;> simp [spec,Spec.L,Spec.R,left,right,StencilClipGate.mask,
      StencilPivotScalar.raw,factors,Field.div_eq_mul_inv] <;> split <;> grind
  | attach row h r g t d =>
    cases row <;> simp [spec,Spec.L,Spec.R,left,right,StencilClipGate.mask,
      StencilPivotScalar.raw,StencilClipPatch.sign,factors,wrap,alpha,external,ParityProjection.turn,
      Field.div_eq_mul_inv] <;> grind

def mask (z : Frontline F P) (stage : Nat→Nat) (m : Nat→Bool) (inactive : Bool) (p : Nat) :=
  match z.desk.shelf.axes.find? (fun i=>stage i=p) with
  | Option.none => inactive
  | some i => m i

variable {J : Spec} {stage : Nat→Nat} {high : Nat}

structure Safe (s z : Frontline F P) (J : Spec) : Prop where
  pivot : s.desk.shelf.M J.row J.col≠0
  fresh : J.border=true→live z J.tip ∧ live z J.bud

def Spec.tipSlot (J : Spec) (stage : Nat→Nat) := if J.border then stage J.tip else 0
def Spec.budSlot (J : Spec) (stage : Nat→Nat) := if J.border then stage J.bud else 0

def Spec.op (J : Spec) (s z : Frontline F P) (stage : Nat→Nat) :=
  installRank z stage (J.L s.desk.shelf.M) (J.R s.desk.shelf.M)

theorem oldColumn (v : s.desk.shelf.Sparse) (h : Model s name top S)
    (a : Agree s z name stage top high) (m : live z i) (n : live s j) :
    s.desk.shelf.M i j=eval S (stage i) (name j) := by
  by_cases mi : live s i
  · rw [a.keep _ mi m];exact h.eq _ mi _ n
  rw [h.blank _ _ (.inl (a.new _ mi m))]
  exact Classical.byContradiction fun e=>mi (List.mem_append_left _ (v.2 _ _ e).1)

theorem oldRow (v : s.desk.shelf.Sparse) (h : Model s name top S)
    (a : Agree s z name stage top high) (m : live s i) (n : live z j) :
    s.desk.shelf.M i j=eval S (name i) (stage j) := by
  by_cases mj : live s j
  · rw [a.keep _ mj n];exact h.eq _ m _ mj
  rw [h.blank _ _ (.inr (a.new _ mj n))]
  exact Classical.byContradiction fun e=>mj (List.mem_append_right _ (v.2 _ _ e).2)

theorem missing (e : z.desk.shelf.axes.find? (fun i=>stage i=j)=Option.none)
    (m : live z i) : j≠stage i := by
  intro h
  have q:=List.find?_eq_none.mp e i m
  simp [h] at q

theorem patch (a : Agree s z name stage top high) (mi : live z i)
    (mat : J.border=true→live z j) :
    (J.border=true ∧ stage i=(if J.border then stage j else 0)) ↔ J.border=true ∧ i=j := by
  constructor
  · rintro ⟨b,e⟩;rw [ite_eq_left b] at e;exact ⟨b,a.inj _ _ mi (mat b) e⟩
  rintro ⟨b,rfl⟩;exact ⟨b,(ite_eq_left b).symm⟩

theorem vectors (v : s.desk.shelf.Sparse) (h : Model s name top S)
    (a : Agree s z name stage top high) (ok : Safe s z J) :
    Op.rank (left (eval S) (mask z stage J.lhs (!J.rev)) J.rev J.border
      (name J.row) (name J.col) (J.tipSlot stage))
      (right (eval S) (mask z stage J.rhs J.rev) J.rev J.border
      (name J.row) (name J.col) (J.budSlot stage))=J.op s z stage := by
  have md : live s J.row:=List.mem_append_left _ (v.2 _ _ ok.pivot).1
  have mr : live s J.col:=List.mem_append_right _ (v.2 _ _ ok.pivot).2
  have piv:=h.eq _ md _ mr
  unfold Spec.op installRank
  congr 1
  · funext p
    cases e : z.desk.shelf.axes.find? (fun i=>stage i=p) with
    | none =>
      have no : ¬(J.border=true ∧ p=J.tipSlot stage) := by
        rintro ⟨b,w⟩;rw [Spec.tipSlot,ite_eq_left b] at w
        exact missing e (ok.fresh b).1 w
      simp [left,mask,scatter,e,no,StencilClipGate.mask]
    | some i =>
      have m:=List.mem_of_find?_eq_some e
      have key : stage i=p := by simpa using List.find?_some e
      subst p
      have cut:=patch a m (j:=J.tip) (J:=J) (fun b=>(ok.fresh b).1)
      simp only [left,mask,e,scatter,Spec.L,Spec.tipSlot,cut,piv,oldColumn v h a m mr]
  · funext p
    cases e : z.desk.shelf.axes.find? (fun i=>stage i=p) with
    | none =>
      have no : ¬(J.border=true ∧ p=J.budSlot stage) := by
        rintro ⟨b,w⟩;rw [Spec.budSlot,ite_eq_left b] at w
        exact missing e (ok.fresh b).2 w
      simp [right,mask,scatter,e,no,StencilClipGate.mask]
    | some i =>
      have m:=List.mem_of_find?_eq_some e
      have key : stage i=p := by simpa using List.find?_some e
      subst p
      have cut:=patch a m (j:=J.bud) (J:=J) (fun b=>(ok.fresh b).2)
      simp only [right,mask,e,scatter,Spec.R,Spec.budSlot,cut,piv,oldRow v h a md m]

#print axioms vectors
#print axioms unit
end Gate
end WordField
