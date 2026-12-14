import PortChartSignedPeek
import PortChartSignedCutOrder

/-! The capped and uncapped branches use the same ordinary one-step
processor. An empty root or a minimum deadline at or after the
cap exits without executing that processor. -/
namespace PortChart.Cutoff
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open ParityPrice (Lex)
open PortDeadlineTree (Entry)
open PortDeadlineModel (HeapLayout)
open PortLaneScene (Config State budget)
open PortLaneSceneDeadline (Guard Saved)
open PortLaneScanRun (Answer)
open PortChart.PriceBank (regs ptrs lex)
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


def Preloaded (w : Ctrl F P) (p : Option (Lex P)) : Prop :=
  ∀h, p=some h → PriceBank.read w (regs 16)=h

def gate (enabled : Bool) (later : Cmd) : Cmd :=
  if enabled then PriceBank.lex (regs 16) (ptrs 105 106) (block [.lit 103 1]) later
  else later

def step (t : Table) (enabled : Bool) : Cmd :=
  block peek ;;ₚ fork (.le 105 107) (block [.lit 103 1])
    (gate enabled (PortLaneScanRun.body t 102))

def hit (s : Store F) (e : Packet P) := FiveStore.eval s e.2.1 e.2.2
def headTime (e : Packet P) := e.1.1
def trim (p : Option (Lex P)) (es : List (Packet P)) :=
  es.filter (fun e=>before p (headTime e))

structure Label (s : Store F) (e : Packet P) (y : Ctrl F P) : Prop where
  cell : y.field 1=hit s e
  names : PortLaneWholeOutput.decoded y=e.2
  time : PortDeadlineMerge.key y (y.index (y.index 102))=e.1.1
  bound : 128≤y.index 101
  eq : y.index 101=y.index (y.index 102)
  left : 128≤y.index (y.index 101+2)
  right : 128≤y.index (y.index 101+3)

theorem exactKey (pre : Guard a L (e::es) x) (hi : 128≤L) :
    let y:=after sc x peek
    Guard a L (e::es) y ∧ ¬test y (.le 105 107) ∧ PriceBank.read y (ptrs 105 106)=headTime e := by
  obtain ⟨q,h,g,r,o⟩:= looking (sc:=sc) pre hi
  obtain ⟨n,v⟩:=ranked pre
  refine ⟨q,?_,?_⟩
  · simp only [test,r,h];omega
  change (⟨(after sc x peek).value ((after sc x peek).index 105),
    (after sc x peek).value ((after sc x peek).index 106)⟩ : Lex P) = _
  rw [o,h,g]
  exact v

theorem stored (pre : Guard a L es x) (hr : 18≤a.low) (old : Preloaded o p) :
    Preloaded x p := by
  intro h value
  rw [←old _ value]
  change (⟨x.value 16,x.value 17⟩ : Lex P) = ⟨o.value 16,o.value 17⟩
  rw [pre.1.spatial.val 16 (by decide) (by omega),pre.1.spatial.val 17 (by decide) (by omega)]

theorem endStep (pre : Guard a L es x) (hi : 128≤L) (hr : 18≤a.low)
    (old : Preloaded o p) (silent : ∀ e rest,es=e::rest → ¬before p (headTime e)) :
    ∃y,Runs sc u (step t p.isSome) x y (budget a+18) ∧ y.index 103=1 ∧
      y.index 104=1 ∧ Ready a y L := by
  let z:=after sc x peek
  have h : Runs sc u (block peek) x (after sc x peek) 4:=straight _ _ _ _
  have v: Runs sc u (block [.lit 103 1]) z (setI z 103 1) 1:=straight _ _ _ _
  obtain ⟨state,tag,_,flag,_⟩:=looking (sc:=sc) pre hi
  have fin : (setI z 103 1).index 104=1:=state.1.stop
  refine ⟨setI z 103 1,?_,rfl,fin,halted state hi⟩
  cases es with
  | nil =>
    have empty : test z (.le 105 107) := by
      change (after sc x peek).index 105≤(after sc x peek).index 107
      rw [tag,absent pre,flag]
      exact Nat.le_refl _
    exact (h.seq (Runs.yes empty v _)).mono (by omega)
  | cons e es =>
    obtain ⟨_,neg,now⟩:=exactKey (sc:=sc) pre hi
    have veto := silent _ _ rfl
    cases p with
    | none => exact False.elim (veto rfl)
    | some d =>
      have le : PriceBank.read z (regs 16)≤PriceBank.read z (ptrs 105 106) := by
        unfold z
        rw [stored state hr old d rfl,now]
        exact Classical.byContradiction (fun no=>veto (decide_eq_true no))
      have k:=PriceBank.yes (R:=PortLaneScanRun.body t 102) le v
      exact (h.seq (Runs.no neg k _)).mono (by omega)

theorem enterStep (pre : Guard a L (e::es) x) (hi : 128≤L) (hr : 18≤a.low)
    (old : Preloaded o p) (live : before p (headTime e)) :
    ∃y,Runs sc u (step t p.isSome) x y (budget a+18) ∧
      (hit s e=0 → Guard a L es y) ∧
      (hit s e≠0 → y.index 103=2 ∧ y.index 104=1 ∧ Ready a y L ∧ Label s e y) := by
  obtain ⟨state,neg,now⟩:=exactKey (sc:=sc) pre hi
  have h : Runs sc u (block peek) x (after sc x peek) 4:=straight _ _ _ _
  obtain ⟨y,ran,cell,miss,found⟩:=(PortLaneSceneDeadline.checkedGap (sc:=sc) a).first _ _ _ state
  refine ⟨y,?_,miss,?_⟩
  · cases p with
    | none => exact (h.seq (Runs.no neg ran _)).mono (by omega)
    | some d =>
      have no : ¬PriceBank.read (after sc x peek) (regs 16)≤PriceBank.read (after sc x peek) (ptrs 105 106) := by
        rw [stored state hr old d rfl,now]
        exact of_decide_eq_true live
      have k:=PriceBank.no (L:=block [.lit 103 1]) no ran
      exact (h.seq (Runs.no neg k _)).mono (by omega)
  intro nz
  obtain ⟨tag,stop,labels,val,atLeast,eq,m,n,spatial,before,floor,saved⟩:=found nz
  exact ⟨tag,stop,⟨spatial,before,floor,saved⟩,⟨cell,labels,val,atLeast,eq,m,n⟩⟩

#print axioms exactKey
#print axioms stored
#print axioms endStep
#print axioms enterStep
end PortChart.Cutoff
