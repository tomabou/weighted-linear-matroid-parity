import PortSeedRun
import PortLaneBookInit

/-! First-packet publication accounts for every point of the clipped lane:
the head field plus the residual cursor, with padding identically empty. -/
/-! A full literal row-initialization episode: strict price cut followed by the first ordered extraction and update. -/
namespace PortSeedPair
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRecordBank (Trees)
open PortLaunch.Records (base)
open PortScanRecovered (Ready)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 1400000

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : PortRosterBootPC.Ready t price D x}

open PortRecordBank (chosen labels ofLabels)
open PortLaunch.Records (ptr)
open PortRecordRoute (ord)
open FiveScanIndex (Tree items)
open FiveScanFast (axis)
set_option linter.unusedSectionVars false
open PortDeadlineHeap (spine head)
open PortLaneDirectory (Directory)
open PortLaneHeaders (Headers)
open PortLaneLayout (Geometry)
open FiveScanIndex (Good depth)
open PortLaneDirectory (replaceAt)
open PortLaneLayout (record)
open PortSeedThreshold (Edited source root clipped)
open PortIndexPacket (price deadline)
open ParityPrice (Lex)
open FiveScanIndex (extract)
open PortLaneAdvance (Done)
open PortScanSort (levels)
open PortLaneColdLaunch (Init)
open FiveScanIndex (remaining)
open PortLaneLiveRows (contents routeList)
variable {u : Ctrl F P} {k : Nat} {r : Way prior}

abbrev published (prior : PortRosterBootPC.Ready t price D x) (trees : Trees) :=
  leadAt prior trees (queue prior).length

abbrev restTree (prior : PortRosterBootPC.Ready t price D x) (trees : Trees) :=
  tailAt prior trees (queue prior).length

def elements (prior : PortRosterBootPC.Ready t price D x) (trees : Trees) (r : Way prior) :=
  remaining (names prior r) (forbidden prior r) (trimAt prior r (rootTree prior trees r))

def idsAt (prior : PortRosterBootPC.Ready t price D x) (y : Ctrl F P)
    (_ : Way prior) (i : Nat) :=
  128≤i ∧ i+1<x.index 2 ∧ y.index (i+1)<D.N

def edgeAt (prior : PortRosterBootPC.Ready t price D x) (y : Ctrl F P)
    (r : Way prior) (i : Nat) : Nat×Nat :=
  if side prior r then (y.index (speaker prior r+1),y.index (i+1))
  else (y.index (i+1),y.index (speaker prior r+1))

def rowsAt (prior : PortRosterBootPC.Ready t price D x) (trees : Trees) (y : Ctrl F P) :=
  PortLaneBookInit.rows (zone prior).Q (restTree prior trees) (names prior) (forbidden prior)
    (published prior trees) (feeAt prior y) (edgeAt prior y)

def series (prior : PortRosterBootPC.Ready t price D x) (trees : Trees) (y : Ctrl F P) :=
  PortLaneOrder.ordered (rowsAt prior trees y)

theorem publishedEq (trees : Trees) (r : Way prior) :
    published prior trees r=(firstAt prior r (rootTree prior trees r)).1 := by
  unfold published leadAt
  split
  · rfl
  rename_i blank
  rw [rootTree,ite_eq_right blank]
  rfl

theorem restEq (trees : Trees) (r : Way prior) :
    restTree prior trees r=(firstAt prior r (rootTree prior trees r)).2 := by
  simp only [restTree,tailAt]
  split
  · rfl
  rename_i blank
  rw [rootTree,ite_eq_right blank]
  rfl

theorem Padded.exactBody (h : Padded prior y trees) (r : Way prior) :
    contents (published prior trees) (names prior) (forbidden prior) (restTree prior trees) r=
      elements prior trees r := by
  obtain ⟨_,cursor,tail,_⟩ :=
    FiveScanIndex.popped _ (forbidden prior r) (h.cutFacts r).1
  rw [contents,routeList,publishedEq,restEq,firstAt,popAt,cursor,tail]
  unfold elements
  cases remaining (names prior r) (forbidden prior r) (trimAt prior r (rootTree prior trees r)) <;> rfl

theorem Padded.belongs (h : Padded prior y trees) (r : Way prior) {i : Nat}
    (e : i∈elements prior trees r) : i∈(lifted prior).xs :=
  h.rootMem r i ((h.cutFacts r).2.1 (List.mem_filter.mp e).1)

theorem Padded.liveModel (h : Padded prior y trees) :
    PortLaneLiveRows.Model (published prior trees) (names prior) (forbidden prior)
      (restTree prior trees) (idsAt prior y) := by
  constructor
  · intro r eq
    rw [publishedEq,firstAt,popAt] at eq
    rw [restEq,firstAt,popAt]
    exact PortLaneSeries.exhausted _ (h.cutFacts r).1 eq
  intro r i m
  rw [h.exactBody] at m
  obtain ⟨a,b,_,_,j,_⟩ := h.inverted (h.belongs r m)
  exact ⟨a,b,j⟩

theorem Padded.senderAt (h : Padded prior y trees) (r : Way prior) :
    idsAt prior y r (speaker prior r) ∧ y.index (speaker prior r)=forbidden prior r+1 := by
  obtain ⟨a,b,c,_,j,_⟩ := h.inverted (senderMem prior r)
  exact ⟨⟨a,b,j⟩,c⟩

theorem Padded.postTree (h : Padded prior y trees) (r : Way prior) :
    Good (names prior r) (restTree prior trees r) ∧ depth (restTree prior trees r)≤levels D.N := by
  obtain ⟨g,_,d⟩ := h.cutFacts r
  obtain ⟨a,_,_,b⟩ := FiveScanIndex.popped _ (forbidden prior r) g
  rw [restEq]
  exact ⟨a,Nat.le_trans b d⟩

theorem Full.book (h : Full prior trees y z) (p : Padded prior y trees) :
    PortLaneBook.Book (zone prior).heap (zone prior).Q (z.index 60) (rowsAt prior trees y)
      (restTree prior trees) (names prior) (forbidden prior) (published prior trees)
      (feeAt prior y) (edgeAt prior y) (frame prior) z := by
  apply PortLaneBookInit.prepare h.dock.layout h.dock.dir p.liveModel (fun r=>(p.postTree r).1)
  intro r
  rw [←PortLaneLayout.at_cell]
  exact h.slots r

#print axioms publishedEq
#print axioms restEq
#print axioms Padded.exactBody
#print axioms Padded.belongs
#print axioms Padded.liveModel
#print axioms Padded.senderAt
#print axioms Padded.postTree
#print axioms Full.book

end PortSeedPair
