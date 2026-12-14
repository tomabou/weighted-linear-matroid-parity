import PortLaneSceneOutput
import PortLaneProjection
import PortLaneColdPC

/-! Exact oriented contact, not merely its field value, as computed and
returned by the original RAM instructions. Projection preserves visitation
order even when distinct contacts have equal fields or deadlines. -/
namespace PortLaneProofBill
open Lean.Grind PortChart ParityCode ParityRectRun PortDeadlineTree
open PortDeadlineModel (HeapLayout)
open TensorBlocks (Table)
open FiveStore (Store)
open RollKernel (Recipe)
open ParityPrice (Lex)
open PortLaneScanRun (Answer)
set_option linter.unusedSectionVars false
set_option linter.listVariables false
set_option linter.unnecessarySimpa false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {s : Store F} {N w D : Nat} {l : HeapLayout d}
  {origin x : Ctrl F P} {sc : Scalars P} {p : Nat}

def orient (task : FiveScan.Task Nat Nat (Lex P) F) (i : Nat×Nat) : Nat×Nat :=
  if task.g.pos i.1 then i else (i.2,i.1)

theorem byProjected (a : PortLaneScene.Config t u s N w D l origin)
    (task : FiveScan.Task Nat Nat (Lex P) F) (es : List (Entry (Lex P) × (Nat×Nat)))
    (ord : es.map Prod.snd=(FiveScan.order task).map (orient task))
    (value : ∀ e∈FiveScan.order task,
      FiveStore.eval s (orient task e).1 (orient task e).2=FiveScan.lookup task e)
    (warm : PortLaneSceneStart.Warm a es x) :
    ∃ y, Runs sc u (PortLaneScanRun.program t 102) x y
      ((PortLaneScene.budget a+2)*(FiveScan.reads task+1)+3) ∧
      y.index 103=(if (FiveScan.run task).winner.isSome then 2 else 1) ∧
      ∀ i, (FiveScan.run task).winner=some i →
        PortLaneWholeOutput.decoded y=orient task i ∧ y.field 1=FiveScan.lookup task i := by
  let M := fun i : Nat×Nat => FiveStore.eval s i.1 i.2
  let C := fun e : Entry (Lex P) × (Nat×Nat) => M e.2
  let R := FiveScan.lookup task
  let ref := FiveScan.order task
  let f := orient task
  have ran := PortLaneSceneOutput.run (sc:=sc) a (PortLaneSceneStart.ready (sc:=sc) warm)
  change ∃ y, Runs sc u _ x y ((PortLaneScene.budget a+2)*Answer.visits C es+3) ∧
    y.index 103=(Answer.find C es).flag ∧
    (∀ e,Answer.find C es=.hit e → y.field 1=C e ∧ PortLaneWholeOutput.decoded y=e.2) at ran
  obtain ⟨y,walk,status,answer⟩ := ran
  have old := PortLaneProjection.sameValue (F:=F) (A:=Entry (Lex P) × (Nat×Nat)) Prod.snd M C es
    (fun _ _ => rfl)
  have next := PortLaneProjection.sameValue f M R ref (fun e h => (value e h).symm)
  obtain ⟨same,seen⟩ := old
  obtain ⟨refSame,visits⟩ := next
  rw [ord,refSame] at same
  rw [ord,visits] at seen
  have known := PortLaneScanBill.either (a:=task) ref
  rw [←(FiveScan.verified task).1] at known
  have knownWinner : PortLaneScanBill.toOption (Answer.find R ref)=(FiveScan.run task).winner := known.1
  have bound : Answer.visits C es≤FiveScan.reads task+1 := by
    rw [←seen,known.2]
    unfold FiveScan.reads
    omega
  refine ⟨y,walk.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _),?_,?_⟩
  · cases e : Answer.find C es <;> cases g : Answer.find R ref <;>
      simp [e,g,PortLaneProjection.Answer.map] at same <;>
      simpa [e,g,←knownWinner,PortLaneScanBill.toOption,Answer.flag] using status
  · intro i hit
    have g : Answer.find R ref=.hit i := by
      rw [hit] at knownWinner
      cases e : Answer.find R ref <;> simpa [PortLaneScanBill.toOption, e] using knownWinner
    have mem : i∈ref := by
      suffices all : ∀ (ls : List (Nat×Nat)), Answer.find R ls=.hit i → i∈ls from all ref g
      intro ls q
      induction ls with
      | nil => simp [Answer.find] at q
      | cons a rest ih =>
        by_cases e : R a=0
        · exact List.mem_cons_of_mem _ (ih (by simpa [Answer.find,e] using q))
        · have ha : a=i := by simpa [Answer.find,e] using q
          simp [ha]
    rw [g] at same
    cases e : Answer.find C es with
    | none => simp [e,PortLaneProjection.Answer.map] at same
    | hit q =>
      have eq : f i=q.2 := by simpa [e,PortLaneProjection.Answer.map] using same
      have result := answer q e
      have v : C q=R i := by
        change M q.2=R i
        rw [←eq]
        exact value i mem
      exact ⟨result.2.trans eq.symm,result.1.trans v⟩

#print axioms byProjected
end PortLaneProofBill
