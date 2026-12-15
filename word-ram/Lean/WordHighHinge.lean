import WordHighIdle
import WordBiasBorn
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

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {s z : Frontline F P} {w : Books P}
  {l : Log F P} {δ : ParityPrice.Lex P} {xs : Legs}
  {r p t d i j k : Nat} {pool : Nat→Roster} {mark : Nat→Option Nat} {kids : List Nat}
  {routes : Nat→List Nat} {c : Cutout} {memo : Diary}
  {q : Tiles} {b : RebuildLive.State F (ParityPrice.Lex P)} {m : k∈b.w.keys}
open Station (splitKey splitPool father dictionary remarks occupied forgetKey)
open BoardCalendar (orient itinerary)

open ParityPriceRead ParityRoute
open PortController (grand)
variable {storage : Nat→Nat→List Nat} {old : RoundState sc u s w routes storage}
  {ls : List Nat} {f g : Nat→Int} {X Y : ParityPrice.Lex P}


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


open Heritage
open ParityConnectGate (Below)
open WordRAM.Native.Low32.Salary (saved cent)
open WordOrbit.Address (axes)
open WordClockMin (hgt role)
open WordRAM.Native (Enabled)
abbrev donor (s:Frontline F P) (i:Nat) := WordRAM.Native.Low32.Salary.parent s i
include a

theorem donorEntry (rest:Rest sc u s w) (ax:i∈s.desk.shelf.axes) (mi:raw s i=.minus) :
    ∃j r,s.desk.s.g.role j=.plus ∧ s.desk.s.prev (s.desk.s.g.block j)=some r ∧
      s.desk.s.entry j=i := by
  have st:=a.mounted.st
  have v:=st.armed.ready.live
  unfold WordOrbit.raw at mi
  cases own:s.mark (s.desk.s.g.block i) with
  | some d=>
    rw [own] at mi
    have id:i=d:=by split at mi <;>grind
    subst d
    have hi:s.desk.s.g.role i=.minus:=by simpa only [ite_true] using mi
    obtain ⟨j,hj,eq⟩ := st.armed.ready.live.active i (rest.watch _ _ own hi)
    rw [←eq] at own
    cases p : s.desk.s.prev (s.desk.s.g.block j) with
    | none => rw [st.plain.root j hj p] at own;contradiction
    | some r =>
      have f := st.armed.ready.active _ _ hj p
      rw [own] at f
      have ne : i≠j := by intro e;rw [e,hj] at hi;contradiction
      exact ⟨j,r,hj,p,f.2.resolve_right fun u=>ne u.1⟩
  | none=>
    have tag:=own
    rw [own] at mi
    change s.desk.s.g.role i=.minus at mi
    have hi:=mi
    obtain ⟨e,me,tiny⟩ := st.plain.tiny _ ax tag
    have left := (tiny _ (realAxis st (bothEnds me).1)).mpr (.inl rfl)
    have right := (tiny _ (realAxis st (bothEnds me).2)).mpr (.inr rfl)
    have here := (tiny _ ax).mp rfl
    have p := st.plain.align _ me ((congrArg s.mark left).trans tag)
    have alt : ∃j,s.desk.s.g.role j=.plus ∧ s.desk.s.g.block j=s.desk.s.g.block i ∧
        s.desk.s.prev (s.desk.s.g.block j)≠none := by
      rcases p with ⟨_,op,active⟩|⟨_,p₁,p₂,_⟩
      · rcases here with e₁|e₂
        · refine ⟨e.2,?_,right,?_⟩
          · rw [e₁,op] at hi
            cases r : s.desk.s.g.role e.2 <;> simp_all only [reverseRole,reduceCtorEq]
          rw [right,←left]
          rw [e₁] at hi;grind
        refine ⟨e.1,?_,left,?_⟩
        · rw [e₂] at hi;rw [op,hi];rfl
        rw [e₂] at hi
        rw [op,hi] at active
        exact active.resolve_right (by decide)
      grind
    obtain ⟨j,plus,side,pj⟩ := alt
    cases hp : s.desk.s.prev (s.desk.s.g.block j) with
    | none => contradiction
    | some r =>
      have gate := v.book.entrance plus hp
      have gm := (tiny _ (v.bound _ gate.1)).mp (gate.2.trans side)
      have jm := (tiny _ (v.live plus)).mp side
      have ng := (v.book.parent _ _ plus hp).2.2.1
      refine ⟨j,r,plus,hp,?_⟩
      unfold Book.entry
      grind

theorem rawSource (rest:Rest sc u s w) (ax:i∈s.desk.shelf.axes) (act:raw s i≠.idle) :
    let r:=if raw s i=.plus then i else donor s i
    s.desk.s.g.role r=.plus ∧
    w.p i=(if raw s i=.plus then s.desk.s.g.h r else -s.desk.s.g.h r) := by
  have st:=a.mounted.st
  have clear:∀k∈w.cs,w.sets k i=false:=by
    unfold WordOrbit.raw at act
    cases own:s.mark (s.desk.s.g.block i) with
    | none=> exact fun _ mk=>st.ports.unmarked st.escrow.toNetwork own mk
    | some d=>
      have id:i=d:=by rw [own] at act;split at act <;> grind
      subst d;exact (st.escrow.marks _ _ own).2.2
  by_cases pl:raw s i=.plus
  · have hi:s.desk.s.g.role i=.plus:=by
      unfold WordOrbit.raw at pl
      split at pl
      · exact pl
      split at pl <;> grind
    rw [ite_eq_left pl]
    refine ⟨hi,?_⟩
    rw [ite_eq_left pl,←uncovered clear,←st.escrow.ledger.prices _ ((cat a).candidate hi)]
  have mi:raw s i=.minus:=by cases h:raw s i <;>grind
  obtain ⟨j,r,hj,pr,g⟩:=donorEntry a rest ax mi
  obtain ⟨hp,_,_,e⟩:=(cat a).parent j r hj pr
  have gt:=(cat a).entrance hj pr
  have id:donor s i=r:=by
    rw [donor,WordRAM.Native.Low32.Salary.parent,Station.father,←g,Book.entry,gt.2,pr]
    rfl
  simp only [ite_eq_right pl,id]
  refine ⟨hp,?_⟩
  change s.desk.s.g.h r+s.desk.s.g.h (s.desk.s.entry j)=0 at e
  rw [←g,←uncovered (i:=s.desk.s.entry j) (by rw [g];exact clear),
    ←st.escrow.ledger.prices (s.desk.s.entry j) gt.1]
  grind only

#print axioms rawSource
end Signed
end WordRelative
