import WordPriceInterior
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


def Tiny (sc : Scalars P) (u : Input F P) (B : Int) (X : Lex P) :=
  ∃ f, Tagged sc (List.range (grand u)) X f ∧ ∀ l, -B ≤ f l ∧ f l ≤ B

variable {B C : Int}
theorem Tiny.zero (sc : Scalars P) (u : Input F P) (b : 0 ≤ B) : Tiny sc u B 0 := by
  refine ⟨fun _ => 0,?_,fun _ => by dsimp;omega⟩
  rw [Tagged,ParityChain.code_zero _ _ (fun _ _ => rfl),Enc,IntModule.zero_zsmul]
  change ((0:P)+0)+(0+0)=0
  grind

theorem Tiny.neg (a : Tiny sc u B X) : Tiny sc u B (-X) := by
  obtain ⟨f,h,hf⟩ := a
  have z := negative h
  rw [show -(X+X)= -X + -X by grind] at z
  exact ⟨_,z,fun l => by have := hf l;omega⟩

theorem Tiny.add (a : Tiny sc u B X) (b : Tiny sc u C Y) : Tiny sc u (B+C) (X+Y) := by
  obtain ⟨f,h,hf⟩ := a
  obtain ⟨g,m,hg⟩ := b
  have z := joined h m
  rw [show X+X+(Y+Y)= (X+Y)+(X+Y) by grind] at z
  exact ⟨_,z,fun l => by have := hf l;have := hg l;omega⟩

theorem Tiny.mono (a : Tiny sc u B X) (b : B≤C) : Tiny sc u C X := by
  obtain ⟨f,h,hf⟩ := a
  exact ⟨f,h,fun l => by have := hf l;omega⟩

/-- At rest, only *exterior* prices need be carried to the next sheet.
Interior charges are reconstructed afresh from the structural folio. -/
structure Rest (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P) : Prop where
  real : ∀ i∈ends (PortChart.Exit.graph u),s.mark (s.desk.s.g.block i)=none →
    s.desk.s.g.role i=.idle → Tiny sc u 4 (w.p i)
  face : ∀ k∈w.cs,s.mark (s.desk.s.g.block (w.stalk k))=some (w.stalk k) →
    s.desk.s.g.role (w.stalk k)=.idle → Tiny sc u 8 (w.q k)
  watch : ∀ k d,s.mark k=some d → s.desk.s.g.role d=.minus → s.desk.s.candidate d=true

structure Stored (sc : Scalars P) (u : Input F P) (w : Books P) : Prop where
  real : ∀ i∈ends (PortChart.Exit.graph u),Tiny sc u 4 (w.p i)
  face : ∀ k∈w.cs,Tiny sc u 8 (w.q k)

theorem Stored.next {v : Books P} (h : Stored sc u w) (r : Reprice u w v) :
    Stored sc u v := by
  constructor
  · intro i mi
    rcases r.real i mi with eq|eq
    · rw [eq];exact h.real _ mi
    rw [eq];exact (h.real _ mi).neg
  intro k mk
  rcases r.face k mk with eq|⟨m,eq⟩
  · rw [eq];exact Tiny.zero _ _ (by decide)
  rw [eq];exact h.face k m

include a
theorem stalkSide (mk : k∈w.cs) :
    w.stalk k∈s.desk.shelf.axes ∧ s.desk.s.g.block (w.stalk k)=s.desk.s.g.block (w.link k).1 := by
  have net := a.mounted.st.escrow.toNetwork
  unfold Books.stalk
  split
  · exact ⟨(net.axes mk).2,(net.inner _ mk).symm⟩
  exact ⟨(net.axes mk).1,rfl⟩

theorem qStalk (mk : k∈w.cs) (p : Tiny sc u 4 (w.p (w.stalk k))) : Tiny sc u 8 (w.q k) := by
  have d := Slice.docket a.mounted.st a.mounted.stock.cab
  rw [←(d.both mk).2.2]
  have h : Tiny sc u 4 (w.p (Reopen.tip w k)) :=
    interiorTag a (a.mounted.st.escrow.tipData mk).1 ⟨k,mk,(d.both mk).1⟩
  exact h.add p

theorem buried (mk : k∈w.cs)
    (h : s.mark (s.desk.s.g.block (w.stalk k))≠some (w.stalk k)) :
    Tiny sc u 8 (w.q k) := by
  have st := a.mounted.st
  obtain ⟨m,eq⟩ := stalkSide a mk
  obtain ⟨d,p⟩ := st.ports.cover _ mk
  rw [←eq] at p
  obtain ⟨j,mj,_,scope⟩ := st.ports.top _ _ p
  exact qStalk a mk (interiorTag a m ⟨j,mj,(scope _ m).mpr ⟨rfl,fun e=>h (e ▸ p)⟩⟩)

variable (x0 y0 : s.desk.s.Sender) (hit : s.desk.s.g.h x0.val + s.desk.s.g.h y0.val=0)

theorem coveredReal (m : i∈ends (PortChart.Exit.graph u))
    (tag : s.mark (s.desk.s.g.block i)=some d) : Tiny sc u 4 (w.p i) := by
  have st := a.mounted.st
  have ne := Gauge.Signed.realNotMarked st tag m
  have ax := realAxis st m
  obtain ⟨k,mk,_,loc⟩ := st.ports.top _ _ tag
  exact interiorTag a ax ⟨k,mk,(loc _ ax).mpr ⟨rfl,ne⟩⟩

include x0 y0 hit
theorem send (hi : s.desk.s.g.role i=.plus) (clear : ∀k∈w.cs,w.sets k i=false) :
    Tiny sc u 4 (w.p i) := by
  have st := a.mounted.st
  rw [←uncovered clear,←st.escrow.ledger.prices _ ((cat a).candidate hi)]
  exact save a x0 y0 ⟨i,hi⟩ hit

theorem hinge (hj : s.desk.s.g.role j=.plus)
    (pr : s.desk.s.prev (s.desk.s.g.block j)=some r) (g : s.desk.s.entry j=i)
    (clear : ∀k∈w.cs,w.sets k i=false) : Tiny sc u 4 (w.p i) := by
  subst i
  have st := a.mounted.st
  obtain ⟨hp,_,_,t⟩ := (cat a).parent j r hj pr
  change s.desk.s.g.h r+s.desk.s.g.h (s.desk.s.entry j)=0 at t
  rw [←uncovered clear,←st.escrow.ledger.prices (s.desk.s.entry j) ((cat a).entrance hj pr).1,
    show s.desk.s.g.h (s.desk.s.entry j)= -s.desk.s.g.h r by grind only]
  exact Tiny.neg (save a x0 y0 ⟨r,hp⟩ hit)

theorem saveCut (rest : Rest sc u s w) (mk : k∈w.cs) : Tiny sc u 8 (w.q k) := by
  let i := w.stalk k
  by_cases own : s.mark (s.desk.s.g.block i)=some i
  · have st := a.mounted.st
    have clear := (st.escrow.marks _ _ own).2.2
    cases hi : s.desk.s.g.role i with
    | idle => exact rest.face k mk own hi
    | plus => exact qStalk a mk (send a x0 y0 hit hi clear)
    | minus =>
      obtain ⟨j,hj,eq⟩ := st.armed.ready.live.active i (rest.watch _ _ own hi)
      rw [←eq] at own
      cases p : s.desk.s.prev (s.desk.s.g.block j) with
      | none => rw [st.plain.root j hj p] at own;contradiction
      | some r =>
        have f := st.armed.ready.active _ _ hj p
        rw [own] at f
        have ne : i≠j := by intro e;rw [e,hj] at hi;contradiction
        exact qStalk a mk (hinge a x0 y0 hit hj p (f.2.resolve_right fun u=>ne u.1) clear)
  exact buried a mk own

theorem saveReal (rest : Rest sc u s w)
    (m : i∈ends (PortChart.Exit.graph u)) : Tiny sc u 4 (w.p i) := by
  have st := a.mounted.st
  have v := st.armed.ready.live
  cases tag : s.mark (s.desk.s.g.block i) with
  | some d => exact coveredReal a m tag
  | none =>
    have clear : ∀k∈w.cs,w.sets k i=false :=
      fun _ mk => st.ports.unmarked st.escrow.toNetwork tag mk
    cases hi : s.desk.s.g.role i with
    | idle => exact rest.real i m tag hi
    | plus => exact send a x0 y0 hit hi clear
    | minus =>
      have ax := realAxis st m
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
        apply hinge a x0 y0 hit plus hp _ clear
        unfold Book.entry
        grind

theorem saveAll (rest : Rest sc u s w) : Stored sc u w :=
  ⟨fun _ m => saveReal a x0 y0 hit rest m,fun _ m => saveCut a x0 y0 hit rest m⟩

#print axioms saveAll
end Signed
end WordRelative
