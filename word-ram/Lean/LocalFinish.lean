import LocalCrown
/-! Actual payment and retirement after a full wrapping birth. -/
namespace LocalSplice
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildLive RebuildLimbs RebuildChildren RebuildPrices RebuildGateGeometry RebuildScan
  RebuildVirtual RebuildGraftDual RebuildSlack RebuildPartition RebuildGraft RebuildMachine
  RebuildHistory RebuildProgram RebuildFamily RebuildBorderShape RebuildBirth RebuildBorder
  RebuildRep RebuildSupport LocalMarks LocalDiscover LocalPick LocalGrowth LocalProgram
  LocalUnits LocalReserve LocalDriver

variable {F P : Type} [Field F] [IntModule P] [LE P] [LT P]
  {s : State F P} {H J : Nat} {rs : List Nat} {d : Scores}
  {B N : List Nat} {i : Nat}
  {j : Nat} (e : Entrance s rs H d)
open RebuildSelect
open RebuildRetire

variable [DecidableEq F] [DecidableEq P] [DecidableLE P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] (sc : Scalars P)
  (w : Wrapped e) (p : (ends s.w.G).Perm (B++N)) (a : Axis s B N)
  (nd : rs.Nodup)

def afterCharge := advance sc (result e) H (children (result e).w H)
def finish := retired (afterCharge e sc) H (inherited e (layer e.work).root)

include w p a in
theorem newPrice (j : Nat) : (finish e sc).p.q j =
    if j = H then (result e).p.q j - s.p.q H
    else if j ∈ children (result e).w H then (result e).p.q j + s.p.q H
    else (result e).p.q j := by
  have v := resume e sc
  have l : Layer (result e).w H (children (result e).w H) :=
    partition (layer v) (fun _ m t => ⟨_,freshChild e sc,enclosed e w m t⟩)
  change (move (result e).w H (children (result e).w H)
    (delta sc (result e) H (children (result e).w H)) (result e).p).q j = _
  rw [fullPayment e sc w p a,newCut _ l]

include w p a in
theorem emptyParent : (afterCharge e sc).p.q H = 0 := by
  change (finish e sc).p.q H = 0
  rw [newPrice e sc w p a,ite_eq_left rfl,oldCut e (s.keys (layer e.work).root)]
  grind

include w p a in
theorem paidChild : (finish e sc).p.q (key s) = s.p.q H := by
  rw [newPrice e sc w p a,ite_eq_right (childNe (layer e.work).root),ite_eq_left (freshChild e sc)]
  have z : (result e).p.q (key s) = 0 := by
    change (if key s = key s then (0:P) else (base e).p.q (key s)) = 0
    rw [ite_eq_left rfl]
  rw [z]
  grind

include w p a in
theorem otherPrice (m : J ∈ rs) (ne : J ≠ H) : (finish e sc).p.q J = s.p.q J := by
  have no : J ∉ children (result e).w H := fun h => notQueued (resume e sc) h m
  rw [newPrice e sc w p a,ite_eq_right ne,ite_eq_right no,oldCut e (s.keys (e.work.active.pending _ m).1)]

def settle : Program sc (result e) rs := by
  let v := resume e sc
  let c : Cmd (result e) rs := .pay H (reflect e).a (reflect e).σ
    v.queued v.positive v.scores.bare (noMinus e sc w) (noCollision e sc w p a)
  let d : Cmd (afterCharge e sc) rs := .retire H (layer v).root (emptyParent e sc w p a)
  have h : d.Order sc := by
    intro J m
    obtain ⟨ne,hj⟩ := nd.mem_erase_iff.mp m
    exact ⟨ne.symm,(v.first _ hj).imp_left (fun t => ⟨ne.symm,t⟩)⟩
  exact .cons c (fun _ m => v.first _ m) (.cons d h (.done _ _))

include nd w p a in
theorem settlement {T : Type} {A : T → Nat → F} {rows : List T} {K : Nat → Nat → F}
    (rep : BT1 s A rows B N K) (all : ∀ J ∈ rs, Known s J) :
    Active (finish e sc) (rs.erase H) ∧
    BT1 (finish e sc) A rows B N (coeff (settle e sc w p a nd) (coefficients e K)) ∧
    Axis (finish e sc) B N ∧
    (∀ i ∈ ends s.w.G, (finish e sc).p.a i = s.p.a i) ∧
    (∀ J ∈ rs.erase H, Known (finish e sc) J) := by
  let t := settle e sc w p a nd
  have ini := active e sc
  obtain ⟨v,r,_⟩ := checked ini t
  refine ⟨v,finalRep t ini (representation e rep),finalAxis t (supports e a),?_,?_⟩
  · intro i m
    exact ((RebuildRep.history r (representation e rep)).2 _ m).trans (realPrice e m)
  intro J m
  have n := List.mem_of_mem_erase m
  exact RebuildFamily.known r (covered e n (all _ n))

#print axioms newPrice
#print axioms emptyParent
#print axioms paidChild
#print axioms otherPrice
#print axioms settlement

end LocalSplice
