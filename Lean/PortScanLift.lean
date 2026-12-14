import PortScanClip
import PortLaunchRecordABI

/-!
Moving the scan from logical labels to physical record addresses is
order-exact, not merely set-exact. In particular, stable tie decisions,
the strict clock cut, lookup directions and the winning record commute
with this embedding. No injectivity assumption outside active labels.
-/
namespace PortScanLift
open Lean.Grind
open FiveScan (Task Outcome)
open FiveScanFast (axis)
open PortLaunch.Records (ptr)
open ParityPrice (Lex)
open FiveScanTree (model build)

variable {F P : Type} (p : Nat) (z : Task Nat Nat P F)

def raw (p q : Nat) := (q-p)/2
def edge (e : Nat×Nat) := (ptr p e.1,ptr p e.2)
def lane (l : FiveScan.Lane Nat) := (ptr p l.1,l.2.map (ptr p))

def task : Task Nat Nat P F where
  g := ⟨z.g.block ∘ raw p, z.g.pos ∘ raw p, z.g.role ∘ raw p, z.g.h ∘ raw p⟩
  xs := z.xs.map (ptr p)
  M i j := z.M (raw p i) (raw p j)
  cap := z.cap

@[simp] theorem name (i : Nat) : raw p (ptr p i)=i := by unfold raw ptr;omega
theorem size : (task p z).xs.length=z.xs.length := by simp only [task,List.length_map]
theorem lookup (e : Nat×Nat) : FiveScan.lookup (task p z) (edge p e)=FiveScan.lookup z e := by
  simp only [FiveScan.lookup,task,edge,Function.comp_apply,name]

variable [LE P] [DecidableLE P]

theorem sorted : FiveScan.sortedAxis (task p z)=(FiveScan.sortedAxis z).map (ptr p) := by
  unfold FiveScan.sortedAxis
  change (z.xs.map (ptr p)).mergeSort _=_
  symm
  apply List.map_mergeSort
  intro a _ b _
  simp only [FiveScan.heightLe,task,Function.comp_apply,name]

theorem group (r : Bool) : FiveScan.group (task p z) r=(FiveScan.group z r).map (ptr p) := by
  rw [FiveScan.group,sorted,List.filter_map,FiveScan.group]
  congr 2
  funext i
  simp only [FiveScan.high,task,Function.comp_apply,name]

theorem axis_eq (r s : Bool) : axis (task p z) r s=(axis z r s).map (ptr p) := by
  rw [axis,group,List.filter_map,axis]
  congr 2
  funext i
  simp only [task,Function.comp_apply,name]

theorem lanes : FiveScan.lanes (task p z)=(FiveScan.lanes z).map (lane p) := by
  simp only [FiveScan.lanes,group,List.map_flatMap]
  change (z.xs.map (ptr p)).flatMap _=_
  rw [List.flatMap_map]
  rfl

variable [IntModule P]

omit [LE P] [DecidableLE P] in
theorem due (e : Nat×Nat) : FiveScan.due (task p z) (edge p e)=FiveScan.due z e := by
  simp only [FiveScan.due,ParityGuard.deadline,task,edge,Function.comp_apply,name]

theorem order (a b : Nat×Nat) :
    FiveScan.earlier z a b=FiveScan.earlier (task p z) (edge p a) (edge p b) := by
  simp only [FiveScan.earlier,due]

theorem eligible (e : Nat×Nat) :
    FiveScan.eligible (task p z) (edge p e)=FiveScan.eligible z e := by
  simp only [FiveScan.eligible,FiveScan.due,ParityGuard.deadline,FiveScan.below,task,edge,Function.comp_apply,name]
  cases z.cap <;> rfl

theorem stream (l : FiveScan.Lane Nat) :
    FiveScan.stream (task p z) (lane p l)=(FiveScan.stream z l).map (edge p) := by
  have m : (lane p l).2.map ((lane p l).1,·)=(l.2.map (l.1,·)).map (edge p) := by
    simp only [lane,List.map_map]
    rfl
  rw [FiveScan.stream,m,List.filter_map,FiveScan.stream]
  have k : FiveScan.eligible (task p z) ∘ edge p=FiveScan.eligible z := funext (eligible p z)
  rw [k]

theorem merge (d : Nat) (ls : List (FiveScan.Lane Nat)) :
    model (FiveScan.earlier (task p z)) (FiveScan.stream (task p z))
      (build (FiveScan.earlier (task p z)) (FiveScan.next (task p z)) d (ls.map (lane p))) =
    (model (FiveScan.earlier z) (FiveScan.stream z)
      (build (FiveScan.earlier z) (FiveScan.next z) d ls)).map (edge p) := by
  induction d generalizing ls with
  | zero =>
    cases ls with
    | nil => rfl
    | cons l ls =>
      change FiveScanTree.rest _ (FiveScan.next _ (lane p l)) =
        (FiveScanTree.rest _ (FiveScan.next _ l)).map _
      rw [FiveScan.cursor,FiveScan.cursor,stream]
  | succ d ih =>
    simp only [build,FiveScanTree.join,model,List.length_map,←List.map_take,←List.map_drop,ih]
    symm
    exact List.map_merge (fun a _ b _=>order p z a b)

theorem ordered : FiveScan.order (task p z)=(FiveScan.order z).map (edge p) := by
  rw [FiveScan.order,FiveScan.tournament,lanes,FiveScan.levels,size]
  exact merge p z _ _

def answer (out : Outcome Nat P) : Outcome Nat P :=
  ⟨out.time,out.misses.map (edge p),out.winner.map (edge p)⟩

variable [Field F] [DecidableEq F]

omit [LE P] [DecidableLE P] in
theorem inspect (es : List (Nat×Nat)) :
    FiveScan.inspect (task p z) (es.map (edge p))=answer p (FiveScan.inspect z es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,FiveScan.inspect,FiveScan.inspect,lookup]
    split
    · rw [ih];rfl
    · rw [due];rfl

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
theorem run :
    (FiveScanFast.run (task p z)).1=answer p (FiveScanFast.run z).1 := by
  rw [(FiveScanFast.agree _).1,(FiveScanFast.agree _).1,(FiveScan.verified _).1,
    (FiveScan.verified _).1,ordered,inspect]

#print axioms axis_eq
#print axioms ordered
#print axioms run
end PortScanLift

