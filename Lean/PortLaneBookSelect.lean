import PortLaneBook
import PortLaneWinner

/-! The selected lane is derived from its stable candidate stream and
the actual tournament word. No external choice of candidate or record
is needed, including at equal deadlines. -/
namespace PortLaneBookSelect
open Lean.Grind PortChart ParityCode ParityMachine PortDeadlineTree PortLaneHeads
open PortLaneLayout (record)
open PortDeadlineModel (HeapLayout)
open PortLaneOrder (ordered)
open ParityPrice (Lex)
set_option linter.unusedSectionVars false

variable {F P A : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

theorem selected {l : HeapLayout d} {base alloc root : Nat}
    {rows : Lanes (Lex P) A d} {trees : Route d → FiveScanIndex.Tree Nat Nat}
    {names : Route d → Nat → Nat} {forbid : Route d → Nat} {oldHead : Route d → Option Nat}
    {fee : Route d → Nat → Lex P} {edge : Route d → Nat → A} {foot : Nat → Prop}
    (b : PortLaneBook.Book l base alloc rows trees names forbid oldHead fee edge foot x)
    (lo : 100≤root) (ptr : x.index root=l.root) (node : 100≤l.root)
    {e : Entry (Lex P) × A} (first : (ordered rows).head?=some e) :
    ∃ r y, PortLaneTail.select rows=some r ∧
      ordered (rows.advance r)=(ordered rows).tail ∧
      (rows.column r).head?=some (e.1.1,e.2) ∧
      Runs sc u (PortLaneRoot.program root 100 101) x y 14 ∧
      y.index 83=record base r ∧ y.index 101=record base r ∧
      y.index 100=x.index (record base r+2) ∧
      (∀ i, i∉[50,65,83,94,100,101] → y.index i=x.index i) ∧
      y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧ y.index 65=0 := by
  obtain ⟨r,route,slot,rest,atHead⟩ := PortLaneTail.leafEntry rows e first
  have cache := PortLaneOrder.head rows
  rw [first] at cache
  change some e.1=rows.heads.best at cache
  have winner : (l.state x).best=some e.1 := by rw [b.heap,←cache]
  have w : x.index l.root=e.1.2 := by
    rw [l.state_best] at winner
    unfold PortDeadlineMerge.cell at winner
    split at winner
    · contradiction
    · exact congrArg Prod.snd (Option.some.inj winner)
  have correct : x.index (x.index root)=record base r := by
    rw [ptr,w,←slot,b.slot]
  have alive : 100≤x.index (x.index root) := by
    rw [correct]
    exact Nat.le_trans b.layout.high (PortLaneLayout.interval base r).1
  obtain ⟨y,run,tag,save,keep,v,f,rr,zero⟩ :=
    PortLaneRoot.runWithZero (sc:=sc) (u:=u) (x:=x) (sender:=100) (lane:=101)
      lo (ptr ▸ node) (by decide) (by decide) (by decide) (.inr alive)
  have pos : y.index 83≠0 := by rw [tag];omega
  obtain ⟨a,c⟩ := save pos
  have eq : y.index 83=record base r := tag.trans correct
  exact ⟨r,y,route,rest,atHead,run,eq,a.trans eq,by simpa only [eq] using c,keep,v,f,rr,zero⟩

theorem exhausted {l : HeapLayout d} {base alloc : Nat}
    {rows : Lanes (Lex P) A d} {trees : Route d → FiveScanIndex.Tree Nat Nat}
    {names : Route d → Nat → Nat} {forbid : Route d → Nat} {oldHead : Route d → Option Nat}
    {fee : Route d → Nat → Lex P} {edge : Route d → Nat → A} {foot : Nat → Prop}
    (b : PortLaneBook.Book l base alloc rows trees names forbid oldHead fee edge foot x)
    (empty : ordered rows=[]) : x.index l.root=0 := by
  have cache := PortLaneOrder.head rows
  rw [empty] at cache
  change none=rows.heads.best at cache
  rw [←b.heap,l.state_best] at cache
  unfold PortDeadlineMerge.cell at cache
  split at cache <;> first | assumption | contradiction

#print axioms selected
#print axioms exhausted
end PortLaneBookSelect
