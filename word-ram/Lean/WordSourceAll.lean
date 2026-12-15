import WordSourceBoot
import WordCoupon
import WordOrbit
import PortChartRoundEvent
namespace WordRelative
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar PortPivot BoardWalk PortChart.Exit
open PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open ParityDefect (single)
open RebuildMove (bud tip)
open ForestLine.Executable.Desk (Response)

set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {s z : Frontline F P} {w : Books P}
  {l a : Log F P} {δ : Lex P} {xs : Legs}
  {r p t d i j k : Nat} {pool : Nat→Roster} {mark : Nat→Option Nat} {kids : List Nat}
  {routes : Nat→List Nat} {c : Cutout} {memo : Diary}
  {q : Tiles} {b : RebuildLive.State F (Lex P)} {m : k∈b.w.keys}
open Station (splitKey splitPool father dictionary remarks occupied forgetKey)
open BoardCalendar (orient itinerary)

open ParityPriceRead ParityRoute
open PortController (grand)
variable {storage : Nat→Nat→List Nat} {old : RoundState sc u s w routes storage}
  {ls : List Nat} {f g : Nat→Int} {X Y : Lex P}


open PortController SinglePortStart PortChart PortEvent ParityMachine ParityRectRun
open ParityPriceDigits (count)
open Chronicle WordOrbit

open Reopen Reopen.Gauge Reopen.Gauge.Mixed
variable {y : Ctrl F P} {D : Job F P} {T : TensorBlocks.Table} {program : PortChart.Cmd}
namespace Source

theorem empty (zero : u.m=0) : u.right (some []) := by
  have rows : u.rows=[] := by simp [Input.rows,zero]
  change ParityTerminal.Minimum u.a u.rows u.G u.w []
  refine ⟨⟨u.G,List.Perm.refl _⟩,⟨?_,List.nodup_nil,?_⟩,?_⟩
  · rw [rows,ParityLayout.ends_len];rfl
  · intro b h x m
    change x∈([] : List Nat) at m
    contradiction
  intro use good
  have len := good.1
  rw [rows,ParityLayout.ends_len,List.length_nil] at len
  have z : List.filter use u.G=[] := List.length_eq_zero_iff.mp (by omega)
  rw [z]
  grind

theorem odd (e : u.m%2=1) : u.right none :=
  ParityNo.odd_no u.a u.rows u.G (by simpa [Input.rows] using e)

/-- The public arithmetic machine's positive full-row-rank promise,
extended to the zero-row case as well. -/
def Full (u : Input F P) := u.m=0 ∨ u.Legal

theorem legal (a : Full u) (p : u.m ≠ 0) : u.Legal := a.resolve_left p

/-- Computable source-level dispatcher. The large branch uses the real
fixed arithmetic program only to complete the *first* pivot. Subsequent
searches explicitly use Rotor.step and the compact reference reentry. -/
def dispatch (T : TensorBlocks.Table) (sc : Scalars P) (u : Input F P) (a : Full u) : Answer :=
  if z : u.m=0 then some []
  else if o : u.m%2=1 then none
  else if t : u.m=2 then two sc u
  else
    have even : u.m%2=0 := by omega
    have ok := (bootPath T sc (legal a z) even (by omega)).2
    solve (u.m/2-2) (seed ok) (seedDebt ok even)

variable {answer : Answer}

/-- Semantic invoice witness. The bound on opcode steps is **only**
for the legacy preamble. Remainder is actual phase and exposure counts. -/
inductive BillOf (T : TensorBlocks.Table) (sc : Scalars P) (u : Input F P) : Answer → Prop where
  | empty (z : u.m=0) : BillOf T sc u (some [])
  | odd (o : u.m%2=1) : BillOf T sc u none
  | pair (t : u.m=2) (run : ∃ j,
      ParitySquare.Walk (PortPivot.machine [] sc u) u.start j (two sc u) ∧ j≤220*u.m*u.n) :
      BillOf T sc u (two sc u)
  | full {answer : Answer} (big : 4≤u.m) (even : u.m%2=0)
      (first : ∃ j, Segment (PortController.step (initCode T) sc u) u.start (boot T sc u) j ∧
        j≤preambleCost 4 u.m u.n ∧ (boot T sc u).pc=addr (initCode T))
      (ok : Good T sc u (boot T sc u))
      (tx : List (List (WordOrbit.Invoice F P))) (n : Nat)
      (p : Journal (seed ok) tx answer) (len : tx.length=n) (num : n+1=u.m/2)
      (events : (tx.map List.length).sum ≤ n*(32*grand u))
      (ticks : (tx.map clocks).sum ≤ n*(32*grand u))
      (hide : (tx.map WordOrbit.covered).sum ≤ n*(6*grand u))
      (openings : (tx.map exposed).sum ≤ n*(3*grand u))
      (children : (tx.map WordOrbit.marked).sum ≤ n*(3*grand u)) :
      BillOf T sc u answer

theorem allInputs (T : TensorBlocks.Table) (sc : Scalars P) (u : Input F P) (a : Full u) :
    u.right (dispatch T sc u a) ∧ BillOf T sc u (dispatch T sc u a) := by
  unfold dispatch
  split
  next z => exact ⟨empty z,.empty z⟩
  next z =>
    split
    next o => exact ⟨odd o,.odd o⟩
    next o =>
      split
      next t =>
        obtain ⟨run,right⟩ := twoPath sc (legal a z) t
        exact ⟨right,.pair t run⟩
      next t =>
        have even : u.m%2=0 := by omega
        have big : 4≤u.m := by omega
        obtain ⟨walk,ok⟩ := bootPath T sc (legal a z) even big
        obtain ⟨right,tx,j,len,ev,ti,h,op,ki⟩ :=
          solve_correct (c0:=seed ok) ok.2.2.2.2 (seedDebt ok even)
        exact ⟨right,.full big even walk ok tx _ j len (by omega) ev ti h op ki⟩

theorem no_iff (T : TensorBlocks.Table) (sc : Scalars P) (u : Input F P) (a : Full u) :
    dispatch T sc u a=none ↔
      ∀ use : Nat×Nat → Bool, ¬ ParityBridge.Basis u.a u.rows (ends (u.G.filter use)) := by
  have right := (allInputs T sc u a).1
  cases e : dispatch T sc u a with
  | none =>
    rw [e] at right
    exact ⟨fun _ => right,fun _ => rfl⟩
  | some B =>
    rw [e] at right
    change ParityTerminal.Minimum u.a u.rows u.G u.w B at right
    constructor
    · intro bad;contradiction
    intro impossible
    obtain ⟨R,part⟩ := right.1
    have nd : (ends u.G).Nodup := by rw [ParityPad.given];exact List.nodup_range
    have nd' := (ParityLayout.ends_perm part).nodup_iff.mp nd
    rw [ParityLayout.ends_append] at nd'
    let use := fun p => decide (p∈B)
    have yes : List.filter use B=B := List.filter_eq_self.mpr (by simp [use])
    have no : List.filter use R=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro p m
      have fail : p∉B := fun a => (List.nodup_append.mp nd').2.2 _ (ParityNo.fst_mem_ends _ _ a)
        _ (ParityNo.fst_mem_ends _ _ m) rfl
      simp [use,fail]
    have perm := part.filter use
    rw [List.filter_append,yes,no,List.append_nil] at perm
    exact False.elim (impossible use (ParityTerminal.basis_perm _ _ right.2.1
      (ParityLayout.ends_perm perm.symm)))

#print axioms allInputs
#print axioms no_iff
end Source
end WordRelative
