import PortChartBoundaryCell
/-! Each surviving or temporary active slot has a concrete old source.
The test for passing a contact uses both endpoint masks. -/
namespace PortChart.Exit.Boundary
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ParityShieldRound ParityShieldCarry ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open ParityBridge ParityInsertAug ParityNonzero ParityConnectPivot
  PortChart.Boundary ParityBud
open ParityPivotDual (col)
variable {b : Proposal F (Lex P)} {G : ParityBR.Graph Nat}
  {v n : Nat→Lex P} {A M : Nat→Nat→F} {e r t : Nat}

variable {side : Bool} {o d : Option Nat} {z g : Nat}

def src (b : Proposal F (Lex P)) (k : Nat) :=
  (b.tags b.matching).src (b.active k).row

def copies (b : Proposal F (Lex P)) (side : Bool) (k : Nat) :=
  if side then (b.active k).col else (b.active k).row

def shadow (b : Proposal F (Lex P)) (side : Bool) (k : Nat) :=
  if side then src b k else b.matching (src b k)

def originalList (b : Proposal F (Lex P)) (side : Bool) :=
  if side then b.beforeRows else b.beforeCols

def bank (b : Proposal F (Lex P)) (side : Bool) :=
  if side then b.src else b.beforeCols++b.T

inductive Origin (b : Proposal F (Lex P)) (side : Bool) : Nat→Nat→Option Nat→Prop
  | first {i : Nat} (m : i∈originalList b side) : Origin b side i i none
  | copy {k : Nat} (n : k∈b.new) :
      Origin b side (copies b side k) (shadow b side k) (some k)

def allows (b : Proposal F (Lex P)) (i : Nat) (o : Option Nat) (j : Nat) : Bool :=
  match o with
  | none => true
  | some k => decide (b.zones k i=b.zones k j)

def bothWays (M : Nat→Nat→F) (side : Bool) (i j : Nat) := if side then M i j else M j i

def panel (b : Proposal F (Lex P)) := bothWays (b.installed b.matching)

theorem originAt (mi : i∈bank b side) : ∃x o,Origin b side i x o := by
  cases side
  · change i∈b.beforeCols++b.T at mi
    rcases List.mem_append.mp mi with m|m
    · exact ⟨_,_,.first m⟩
    obtain ⟨p,mp,rfl⟩:=List.mem_map.mp m
    obtain ⟨k,mk,rfl⟩:=List.mem_map.mp mp
    exact ⟨_,_,.copy mk⟩
  change i∈b.src at mi
  rcases List.mem_append.mp mi with m|m
  · exact ⟨_,_,.first m⟩
  obtain ⟨p,mp,rfl⟩:=List.mem_map.mp m
  obtain ⟨k,mk,rfl⟩:=List.mem_map.mp mp
  exact ⟨_,_,.copy mk⟩

theorem Origin.banked (m : Origin b side i x o) : i∈bank b side := by
  cases m with
  | first m =>
    cases side <;> exact List.mem_append_left _ m
  | @copy k mk =>
    have act : b.active k∈b.newGates := List.mem_map.mpr ⟨_,mk,rfl⟩
    cases side <;> exact List.mem_append_right _ (List.mem_map.mpr ⟨_,act,rfl⟩)

theorem ports (ann : Annotated b G) (n : k∈b.new) :
    ParityConnectGate.Ports b.zones b.cs b.active k :=
  ParityConnectSlots.carried (ann.scan.ports _ (List.mem_append_right _ n))

theorem current (n : k∈b.new) : b.active k∈b.newGates :=
  List.mem_map.mpr ⟨_,n,rfl⟩

theorem srcR (ann : Annotated b G) (n : k∈b.new) : src b k∈b.X :=
  ann.schedule.fromRow _ (current n)
theorem srcC (ann : Annotated b G) (n : k∈b.new) : b.matching (src b k)∈b.Y :=
  (ann.only.1.row _ (srcR ann n)).1

theorem Origin.base (m : Origin b side i x o) (ann : Annotated b G) :
    x∈originalList b side := by
  cases m with
  | first m => exact m
  | copy n =>
    have ht:=ParityAugPrice.on_path ann.d ann.plan
    cases side
    · exact ht.2 (srcC ann n)
    exact ht.1 (srcR ann n)

theorem covers (ann : Annotated b G) (n : k∈b.new) (i : Nat) :
    (allows b (b.active k).col (some k) i=true ↔ (b.active k).mark i=false) ∧
    (allows b (b.active k).row (some k) i=true ↔ (b.active k).mark i=true) := by
  have e:=(ports ann n).same i
  have f:=ParityConnectGate.side (ports ann n)
  unfold ParityPeelPass.inside at e
  simp only [allows,decide_eq_true_eq,f.1,f.2]
  cases ma:(b.active k).mark i <;> cases t:(b.active k).tipRow <;>
    cases z:b.zones k i <;> simp [ma,t,z] at *

theorem image (ann : Annotated b G)
    (r : Origin b true i x o) (c : Origin b false j y d) :
    b.installed b.matching i j =
      if allows b i o j=true ∧ allows b j d i=true then b.M x y else 0 := by
  cases r with
  | first mr =>
    cases c with
    | first mc => simpa [allows] using inside ann mr mc
    | @copy l ml =>
      have dest:=(ParityAugPrice.on_path ann.d ann.plan).2 (srcC ann ml)
      have z:=ParityInstall.column (M:=b.M) (widen ann) dest (current ml) mr
      unfold ParityInstall.FC at z
      change b.installed b.matching i (b.active l).row=
        if (b.active l).mark i then b.installed b.matching i (b.matching (src b l)) else 0 at z
      rw [show allows b i none (copies b false l)=true from rfl]
      simp only [copies,shadow,Bool.false_eq_true,ite_false,true_and,(covers ann ml i).2]
      rw [z,inside ann mr dest]
  | @copy k mk =>
    have dest:=(ParityAugPrice.on_path ann.d ann.plan).1 (srcR ann mk)
    cases c with
    | first mc =>
      have z:=ParityInstall.line (M:=b.M) (widen ann) (current mk) mc
      unfold ParityInstall.FR at z
      change b.installed b.matching (b.active k).col j=
        if (b.active k).mark j then 0 else b.installed b.matching (src b k) j at z
      rw [show allows b j none (copies b true k)=true from rfl]
      simp only [copies,shadow,ite_true,and_true,(covers ann mk j).1]
      rw [z,inside ann dest mc]
      cases (b.active k).mark j <;> simp
    | @copy l ml =>
      have q:=(ParityAugPrice.on_path ann.d ann.plan).2 (srcC ann ml)
      simp only [copies,shadow,Bool.false_eq_true,ite_false,ite_true,
        (covers ann mk (b.active l).row).1,(covers ann ml (b.active k).col).2]
      exact PortChart.Boundary.joint (widen ann) b.M (current mk) (current ml) q

theorem picture (ann : Annotated b G)
    (r : Origin b side i x o) (c : Origin b (!side) j y d) :
    panel b side i j =
      if allows b i o j=true ∧ allows b j d i=true then bothWays b.M side x y else 0 := by
  cases side
  · have e:=image ann c r
    change b.installed b.matching j i=_
    rw [e]
    split <;> split <;> grind only [bothWays]
  exact image ann r c

#print axioms originAt
#print axioms Origin.banked
#print axioms ports
#print axioms current
#print axioms srcR
#print axioms srcC
#print axioms Origin.base
#print axioms covers
#print axioms image
#print axioms picture
end PortChart.Exit.Boundary
