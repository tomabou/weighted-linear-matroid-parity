import PortLaneProofDeadline
import PortLaneSceneDeadlineGap

/-! Clone/stack gap invariant for the unmodified machine. -/
namespace PortLaneProofDeadline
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

open PortLaneProofBill (orient)

open PortLaneSceneDeadline (Saved)
theorem byProjectedGap (a : PortLaneScene.Config t u s N w D l origin)
    (task : FiveScan.Task Nat Nat (Lex P) F) (es : List (Entry (Lex P) × (Nat×Nat)))
    (ord : (es.map fun e=>(e.1.1,e.2))=(FiveScan.order task).map (packed task))
    (value : ∀ e∈FiveScan.order task,
      FiveStore.eval s (orient task e).1 (orient task e).2=FiveScan.lookup task e)
    (warm : PortLaneSceneStart.Warm a es x) {L : Nat} (hi : 128≤L)
    (space : x.index 60+4*a.levels*es.length≤L) (old : Saved L a.scratch origin x) :
    ∃ y, Runs sc u (PortLaneScanRun.program t 102) x y
      ((PortLaneScene.budget a+2)*(FiveScan.reads task+1)+3) ∧
      y.index 103=(if (FiveScan.run task).winner.isSome then 2 else 1) ∧
      ∀ i, (FiveScan.run task).winner=some i →
        PortLaneWholeOutput.decoded y=orient task i ∧ y.field 1=FiveScan.lookup task i ∧
        PortIndexPacket.price y (y.index 101)=FiveScan.due task i ∧ 128≤y.index 101 ∧
        128≤y.index (y.index 101+2) ∧ 128≤y.index (y.index 101+3) ∧
        PortScanArena.Protected t u a.low origin y ∧
        (∀ j,128≤j → j<a.low → y.index j=origin.index j) ∧ y.index 87=a.scratch ∧ Saved L a.scratch origin y := by
  let M := fun i : Lex P × (Nat×Nat) => FiveStore.eval s i.2.1 i.2.2
  let keep := fun e : Entry (Lex P) × (Nat×Nat) => (e.1.1,e.2)
  let C := fun e : Entry (Lex P) × (Nat×Nat) => M (keep e)
  let R := FiveScan.lookup task
  let ref := FiveScan.order task
  let f := packed task
  have sg : PortLaneSceneDeadline.Guard a L es (after sc x PortLaneScanRun.initialise) := by
    refine ⟨PortLaneSceneStart.ready (sc:=sc) warm,?_,?_⟩
    · rw [PortLaneScanRun.initFrame 60 (by decide) (by decide)]
      exact space
    intro i lo hi'
    have same := PortLaneScanRun.initFrame (sc:=sc) (x:=x) i
      (by unfold PortLaneScanRun.flag;omega) (by unfold PortLaneScanRun.stopFlag;omega)
    exact ⟨same.trans (old i lo hi').1,(old i lo hi').2⟩
  have ran := PortLaneSceneDeadline.runGap (sc:=sc) a sg
  change ∃ y, Runs sc u _ x y ((PortLaneScene.budget a+2)*Answer.visits C es+3) ∧
    y.index 103=(Answer.find C es).flag ∧
    (∀ e,Answer.find C es=.hit e → y.field 1=C e ∧ PortLaneWholeOutput.decoded y=e.2 ∧
        PortDeadlineMerge.key y (y.index (y.index 102))=e.1.1 ∧
        128≤y.index 101 ∧ y.index 101=y.index (y.index 102) ∧
        128≤y.index (y.index 101+2) ∧ 128≤y.index (y.index 101+3) ∧
        PortScanArena.Protected t u a.low origin y ∧
        (∀ j,128≤j → j<a.low → y.index j=origin.index j) ∧ y.index 87=a.scratch ∧ Saved L a.scratch origin y) at ran
  obtain ⟨y,walk,status,answer⟩ := ran
  have old := PortLaneProjection.sameValue (F:=F) (A:=Entry (Lex P) × (Nat×Nat)) keep M C es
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
      simpa [e,g,←knownWinner,PortLaneScanBill.toOption,Answer.flag] using! status
  · intro i hit
    have g : Answer.find R ref=.hit i := by
      rw [hit] at knownWinner
      cases e : Answer.find R ref <;> simpa [PortLaneScanBill.toOption, e] using! knownWinner
    have mem : i∈ref := by
      suffices all : ∀ (ls : List (Nat×Nat)), Answer.find R ls=.hit i → i∈ls from all ref g
      intro ls q
      induction ls with
      | nil => simp [Answer.find] at q
      | cons a rest ih =>
        by_cases e : R a=0
        · exact List.mem_cons_of_mem _ (ih (by simpa [Answer.find,e] using! q))
        · have ha : a=i := by simpa [Answer.find,e] using! q
          simp [ha]
    rw [g] at same
    cases e : Answer.find C es with
    | none => simp [e,PortLaneProjection.Answer.map] at same
    | hit q =>
      have eq : f i=keep q := by simpa [e,PortLaneProjection.Answer.map] using! same
      have result := answer q e
      have v : C q=R i := by
        change M (keep q)=R i
        rw [←eq]
        exact value i mem
      obtain ⟨fval,tag,cost,above,addr,le,re,frame,tape,floor⟩ := result
      refine ⟨tag.trans (congrArg Prod.snd eq.symm),fval.trans v,?_,above,le,re,frame,tape,floor⟩
      rw [addr]
      exact cost.trans (congrArg Prod.fst eq.symm)


#print axioms byProjectedGap

end PortLaneProofDeadline
