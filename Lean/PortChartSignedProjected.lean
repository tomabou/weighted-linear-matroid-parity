import PortChartSignedWalk
import PortLaneProofDeadlineGap

/-! Stable projected stream with the real heap's deadlines. The proof
of rejection discards an entire late suffix, even when every field
value there would vanish. No sorting or tie oracle is added. -/
namespace PortChart.Cutoff
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open ParityPrice (Lex)
open PortDeadlineTree (Entry)
open PortDeadlineModel (HeapLayout)
open PortLaneScene (Config State budget)
open PortLaneSceneDeadline (Guard Saved)
open PortLaneScanRun (Answer)
open PortChart.PriceBank (read regs ptrs lex)
open FiveStore (Store)
open TensorBlocks (Table)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {t : Table} {u : Input F P} {sc : Scalars P}
  {s : Store F} {N w D d L : Nat} {l : HeapLayout d}
  {o x y z : Ctrl F P} {a : Config t u s N w D l o}
  {p : Option (Lex P)}

variable {es : List (Packet P)} {e : Packet P}


open PortLaneProofBill (orient)
open PortLaneProofDeadline (packed)

set_option linter.listVariables false
set_option linter.unnecessarySimpa false
variable [LT P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {task : FiveScan.Task Nat Nat (Lex P) F}

abbrev Erase (e : Packet P) := (e.1.1,e.2)
def Ordered (es : List (Packet P)) (task : FiveScan.Task Nat Nat (Lex P) F) :=
  es.map Erase=(FiveScan.order task).map (packed task)

theorem monotone (ord : Ordered es task) : Chain es := by
  let r : Lex P × (Nat×Nat) → Lex P × (Nat×Nat) → Prop := fun x y => x.1≤y.1
  have h : (es.map Erase).Pairwise r := by
    rw [show es.map Erase=_ from ord,List.pairwise_map]
    exact FiveScan.sorted task
  rw [List.pairwise_map] at h;exact h

theorem projected (ord : Ordered es task) (openCap : task.cap=none) (p : Option (Lex P)) :
    Ordered (trim p es) (capped task p) := by
  have base : capped task none=task:=by unfold capped;rw [←openCap]
  unfold Ordered at ord
  have h := congrArg (List.filter (fun z:Lex P×(Nat×Nat)=>before p z.1)) ord
  rw [List.filter_map,List.filter_map] at h
  unfold Ordered
  rw [orderCut,base]
  exact h

theorem readable (ord : Ordered es task)
    (value : ∀ e∈FiveScan.order task,
      FiveStore.eval s (orient task e).1 (orient task e).2=FiveScan.lookup task e)
    (ran : Done s es y) :
    Answer.visits (hit s) es ≤ FiveScan.reads task + 1 ∧
    y.index 103=(if (FiveScan.run task).winner.isSome then 2 else 1) ∧
    ∀ i, (FiveScan.run task).winner=some i →
      PortLaneWholeOutput.decoded y=orient task i ∧ y.field 1=FiveScan.lookup task i ∧
      PortIndexPacket.price y (y.index 101)=FiveScan.due task i ∧ 128≤y.index 101 ∧
      128≤y.index (y.index 101+2) ∧ 128≤y.index (y.index 101+3) := by
  unfold Ordered at ord
  let M := fun i : Lex P × (Nat×Nat) => FiveStore.eval s i.2.1 i.2.2
  let keep := @Erase P
  let C := hit (P:=P) s
  let R := FiveScan.lookup task
  let ref := FiveScan.order task
  let f := packed task
  obtain ⟨status,answer⟩:=ran
  change y.index 103=(Answer.find C es).flag at status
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
  refine ⟨bound,?_,?_⟩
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
      have eq : f i=keep q := by simpa [e,PortLaneProjection.Answer.map] using same
      have result := answer q e
      have v : C q=R i := by
        change M (keep q)=R i
        rw [←eq]
        exact value i mem
      obtain ⟨fval,tag,cost,above,addr,le,re⟩ := result
      refine ⟨tag.trans (congrArg Prod.snd eq.symm),fval.trans v,?_,above,le,re⟩
      rw [addr]
      exact cost.trans (congrArg Prod.fst eq.symm)



theorem actual (ord : Ordered es task) (openCap : task.cap=none)
    (value : ∀ e∈FiveScan.order task,
      FiveStore.eval s (orient task e).1 (orient task e).2=FiveScan.lookup task e)
    (h : PortLaneSceneStart.Warm a es x) (hi : 128≤L) (hr : 18≤a.low)
    (space : x.index 60+4*a.levels*es.length≤L) (keep : Saved L a.scratch o x)
    (old : Preloaded o p) :
    let z:=capped task p
    ∃y,Runs sc u (program t p.isSome) x y ((budget a+20)*(FiveScan.reads z+1)+3) ∧
      Ready a y L ∧ y.index 103=(if (FiveScan.run z).winner.isSome then 2 else 1) ∧
      ∀ i, (FiveScan.run z).winner=some i →
        PortLaneWholeOutput.decoded y=orient z i ∧ y.field 1=FiveScan.lookup z i ∧
        PortIndexPacket.price y (y.index 101)=FiveScan.due z i ∧ 128≤y.index 101 ∧
        128≤y.index (y.index 101+2) ∧ 128≤y.index (y.index 101+3) := by
  obtain ⟨y,tr,post,r⟩:=run (sc:=sc) h hi hr space keep old (monotone ord)
  have base : capped task none=task:=by unfold capped;rw [←openCap]
  have vals : ∀ e∈FiveScan.order (capped task p),
      FiveStore.eval s (orient task e).1 (orient task e).2=FiveScan.lookup task e := by
    rw [orderCut,base]
    exact fun e m=>value _ (List.mem_filter.mp m).1
  obtain ⟨k,status,answer⟩:=readable (projected ord openCap p) vals r
  exact ⟨y,tr.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ k) _),post,status,answer⟩

#print axioms monotone
#print axioms projected
#print axioms readable
#print axioms actual
end PortChart.Cutoff
