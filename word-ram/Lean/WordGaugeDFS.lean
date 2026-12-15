import WordGaugeMask
import WordDyadic
import WordTreeContact
/-! One phase-wide permutation of *real perturbation indices*. Empty
and equal projected masks are permitted. Clipping and reusing a cut ID
cannot add a new interval to this permutation. -/
namespace WordOrbit.Raw
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open ParityGuard (Role move)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
variable {s v : Frontline F P} {w : Books P} {i j k d t : Nat} {δ : Lex P} {c : Cutout}

variable {w₀ : Books P} {n : Nat} {xs : List Nat}

def onTag (w : Books P) (k l : Nat) := w.sets k (2*l)
def rep (n : Nat) (w : Books P) (k : Nat) :=
  ((List.range n).find? (onTag w k)).getD 0

def visible (n : Nat) (w : Books P) :=
  w.cs.filter fun k=>((List.range n).find? (onTag w k)).isSome

def Interval (xs : List Nat) (p : Nat→Prop) :=
  ∃ l m r : List Nat,xs=l++m++r ∧ ∀i,i∈m ↔ p i

def Layout (n : Nat) (w : Books P) (xs : List Nat) :=
  xs.Perm (List.range n) ∧ ∀k∈w.cs,Interval xs (fun j=>j<n ∧ onTag w k j=true)

theorem repOn (m : k∈visible n w) :
    rep n w k∈List.range n ∧ onTag w k (rep n w k)=true := by
  have val := (List.mem_filter.mp m).2
  unfold rep
  cases e : (List.range n).find? (onTag w k) with
  | none => rw [e] at val;contradiction
  | some d => exact ⟨List.mem_of_find?_eq_some e,List.find?_some e⟩

theorem layout (a : Docket w) (n : Nat) : ∃ xs, Layout n w xs := by
  have old : WordTree.Ordered (onTag w) w.cs := by
    apply List.Pairwise.imp _ (WordTree.ordered a.shape)
    intro k j keep i l hi hl
    exact keep (2*i) (2*l) hi hl
  have ord : WordTree.Ordered (onTag w) (visible n w) :=
    old.sublist (List.filter_sublist)
  by_cases empty : List.range n=[]
  · refine ⟨[],by rw [empty],fun k m=>⟨[],[],[],rfl,?_⟩⟩
    intro i
    have eq := congrArg List.length empty
    simp only [List.length_range,List.length_nil] at eq
    simp [eq]
  obtain ⟨t,ok⟩ := WordTree.shape (tip:=rep n w) empty ord
    (fun _ m _=>(repOn m).1) (fun _ m=>(repOn m).2)
  refine ⟨_,ok.perm,?_⟩
  intro k m
  by_cases live : k∈visible n w
  · obtain ⟨l,u,r,h,e⟩ := WordDyadic.mask_interval ok live ⟨_,repOn live⟩
    refine ⟨l,u,r,h,fun i=>?_⟩
    rw [e.mem_iff,WordTree.sub,List.mem_filter,List.mem_range]
  refine ⟨[],[],WordTree.leaves t,rfl,?_⟩
  intro i
  constructor
  · intro e;contradiction
  rintro ⟨mi,valid⟩
  apply False.elim;apply live
  apply List.mem_filter.mpr
  refine ⟨m,?_⟩
  cases e : (List.range n).find? (onTag w k) with
  | none => exact False.elim (List.find?_eq_none.mp e _ (List.mem_range.mpr mi) valid)
  | some d => rfl

def ForSheet (n : Nat) (w : Books P) (xs : List Nat) (x : Sheet F P) :=
  ∀ i∈x.line.desk.shelf.axes,x.line.desk.s.g.role i=.idle →
  ∀d,x.line.mark (x.line.desk.s.g.block i)=some d →
    ∃ k∈w.cs,w.stalk k=d ∧
      Interval xs (fun j=>j<n ∧ x.line.desk.s.owner j=x.line.desk.s.g.block i)

theorem localMask (a : Ready sc u x) (h : Inherited w₀ x.line x.book)
    (l : Layout (grand u) w₀ xs) : ForSheet (grand u) w₀ xs x := by
  intro i m idle d own
  obtain ⟨k,hk,eq,same⟩:=fixedMask a h m idle own
  obtain ⟨L,M,R,parts,view⟩:=l.2 _ hk
  refine ⟨k,hk,eq,L,M,R,parts,fun j=>?_⟩
  rw [view]
  exact and_congr_right fun hj=>(same j hj).symm

open WordRelative.Source WordRelative
variable {ls : List (Invoice F P)} {ts : List (WordAudit.Tick F P)}
  {c₀ : Cursor sc u}

theorem allMasks (p : Chain a D y E bs ts ls) (h : Inherited w₀ x.line x.book)
    (l : Layout (grand u) w₀ xs) :
    ForSheet (grand u) w₀ xs y ∧ ∀r∈ls,ForSheet (grand u) w₀ xs r.tick.base := by
  induction p with
  | stop => exact ⟨localMask (by assumption) h l,by simp⟩
  | @cons x a D y z E G b bs r ts m ls δ step paid issued act fee price rest ih =>
    obtain ⟨last,all⟩:=ih (advance paid h)
    refine ⟨last,?_⟩
    intro t mt
    rcases List.mem_cons.mp mt with rfl|mem
    · simp only [issued.whereAt]
      exact localMask a h l
    exact all _ mem

theorem phaseMasks (p : Phase c₀ ls) :
    ∃xs,Layout (grand u) c₀.x.book xs ∧
      ForSheet (grand u) c₀.x.book xs (contactAt c₀).x ∧
      ∀r∈ls,ForSheet (grand u) c₀.x.book xs r.tick.base := by
  obtain ⟨D,E,bs,ts,t,c⟩:=p.trace
  have h:=c₀.ok.state.mounted
  obtain ⟨xs,l⟩:=layout (Slice.docket h.st h.stock.cab) (grand u)
  exact ⟨xs,l,allMasks c (start _ _) l⟩

#print axioms phaseMasks
end WordOrbit.Raw

