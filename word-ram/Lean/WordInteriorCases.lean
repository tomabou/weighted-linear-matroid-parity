import WordSenderBias
import WordPriceRun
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
  {l : Log F P} {δ : Lex P} {xs : Legs}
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
variable {T : TensorBlocks.Table} {x y : Sheet F P} {D E : PortLedger.Record}
    {go : Rotor.Ready sc u x} {bill : Bill} {n : Nat}
    {c0 : Rotor.Cursor sc u} {inv : List (WordOrbit.Invoice F P)}
namespace Signed


open WordSize ParityPricePlain ParityGrowth
variable (a : RoundInvariant sc u s w routes storage)
variable {W : Nat}



open Heritage
open ParityConnectGate (Below)

theorem inner (ord : List.Pairwise (fun x y => ¬Below w.sets y x) ls)
    (on : ∃ k∈ls,w.sets k i=true) :
    ∃ k∈ls,w.sets k i=true ∧ ∀ j∈ls, j≠k → Below w.sets j k → w.sets j i=false := by
  induction ls with
  | nil => simp at on
  | cons k ls ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    by_cases p : w.sets k i=true
    · exact ⟨k,List.mem_cons_self,p,fun j m ne low => False.elim (first j ((List.mem_cons.mp m).resolve_left ne) low)⟩
    obtain ⟨l,hl,v⟩ := on
    obtain ⟨z,m,hit,skip⟩ := ih tail ⟨l,(List.mem_cons.mp hl).resolve_left (by grind),v⟩
    refine ⟨z,List.mem_cons_of_mem _ m,hit,?_⟩
    intro j mj ne low
    rcases List.mem_cons.mp mj with rfl|t
    · exact Bool.eq_false_iff.mpr p
    exact skip _ t ne low

theorem least (top : Topology w) (on : ∃ k∈w.cs,w.sets k i=true) :
    ∃ k∈w.cs,w.sets k i=true ∧ ∀ j∈w.cs, j≠k → Below w.sets j k → w.sets j i=false := by
  obtain ⟨k,m,inK,small⟩ := inner (i:=i) top.order
    (by simpa only [List.mem_reverse] using on)
  exact ⟨k,List.mem_reverse.mp m,inK,fun j n => small j (List.mem_reverse.mpr n)⟩

include a
theorem classify (m : i∈s.desk.shelf.axes) (on : ∃k∈w.cs,w.sets k i=true) :
    (∃k∈w.cs,i=Reopen.tip w k) ∨
    (∃k∈w.cs,∃j,Child w j k ∧ i=Reopen.bud w j) ∨
    (∃k∈w.cs,∃l,Gauge.Plain u w k l ∧ single s.desk.shelf.B (ParityCode.pair l)=false ∧
      l<grand u ∧ (i=2*l ∨ i=2*l+1)) := by
  obtain ⟨k,mk,hk,no⟩ := least a.mounted.stock.cab.top on
  have st := a.mounted.st
  have net := st.escrow.toNetwork
  have d : Docket w := ⟨a.mounted.stock.cab.top,net.unique,net.own,st.escrow.due⟩
  rcases WordSize.classify st m with real|⟨j,mj,opt⟩
  · right;right
    let l := i/2
    have small : l<grand u := realBound a.even real
    have edge : ParityCode.pair l ∈ PortChart.Exit.graph u := PortLaunch.fullPair a.even small
    have pair : i=2*l ∨ i=2*l+1 := by unfold l;omega
    have same (j) (mj : j∈w.cs) : w.sets j (2*l)=w.sets j i := by
      rcases pair with eq|eq
      · rw [←eq]
      exact (net.real _ mj _ edge).trans (congrArg (w.sets j) eq.symm)
    have inK := (same _ mk).trans hk
    refine ⟨k,mk,l,⟨⟨(bothEnds edge).1,inK⟩,fun j c =>
      (same j c.key).trans (no j c.key c.ne c.below)⟩,?_,small,pair⟩
    apply Bool.eq_false_iff.mpr
    intro split
    have off := a.mounted.free _ edge split
    exact Bool.false_ne_true ((st.ports.unmarked net off mk).symm.trans inK)
  have opts : i=Reopen.tip w j ∨ i=Reopen.bud w j := by
    unfold Reopen.tip Reopen.bud;split <;> grind
  rcases opts with tip|bud
  · exact .inl ⟨j,mj,tip⟩
  subst i
  have ne : j≠k := by intro e;subst k;exact Bool.false_ne_true ((d.both mj).2.1.symm.trans hk)
  have eq : w.sets k (Reopen.bud w j)=w.sets k (Reopen.tip w j) :=
    Classical.byContradiction fun v => ne ((d.door mj mk).mp v).symm
  refine .inr (.inl ⟨k,mk,j,⟨mj,ne,d.below mj mk (eq.symm.trans hk),?_⟩,rfl⟩)
  intro l ml jl lk
  by_cases e : l=j
  · exact .inl e
  right
  apply Classical.byContradiction
  intro h
  have one : w.sets l (Reopen.bud w j)=w.sets l (Reopen.tip w j) :=
    Classical.byContradiction fun u0 => e ((d.door mj ml).mp u0)
  exact Bool.false_ne_true ((no l ml h lk).symm.trans (one.trans (jl _ (d.both mj).1)))

#print axioms classify
end Signed
end WordRelative
