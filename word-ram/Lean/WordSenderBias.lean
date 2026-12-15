import WordCPUActive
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


/-- Same midpoint across every sender at this sheet. Sources have
signed opposite half-digits; ordinary coordinates use one sign. -/
def mid (B : List Nat) (l : Nat) : Int :=
  if ParityGrowth.source B l then 0 else ForestLine.coeff B l

def near (B : List Nat) (l : Nat) (z : Int) :=
  -2 ≤ z+z-mid B l ∧ z+z-mid B l ≤ 2

theorem center (B : List Nat) (l : Nat) : -2 ≤ mid B l ∧ mid B l ≤ 2 := by
  unfold mid ForestLine.coeff ParityGrowth.sign
  split <;> first | decide | (split <;> decide)

theorem zero (B : List Nat) (l : Nat) : near B l 0 := by
  unfold near;have := center B l;omega

theorem piece (B : List Nat) (x l : Nat) : near B l (ForestPlain.piece B x l) := by
  by_cases e : l=x/2
  · subst l
    unfold near ForestPlain.piece ParityGrowth.digit mid ForestLine.coeff ParityGrowth.sign
    simp only [ite_true]
    split <;> split <;> decide
  rw [ForestPlain.piece,ParityGrowth.digit,ite_eq_right e]
  exact zero B l

theorem smallPiece (B : List Nat) (x : Nat) : ParityRoute.small (ForestPlain.piece B x) := by
  intro l
  have k := piece B x l
  have m := center B l
  unfold near at k;omega

abbrev cat (a : RoundInvariant sc u s w routes storage) :=
  a.mounted.st.armed.ready.live.book

include a
theorem localNear (x : s.desk.s.Sender) (l : Nat) :
    near s.desk.shelf.B l ((cat a).part x l) := by
  by_cases z : (cat a).part x l=0
  · rw [z];exact zero _ _
  obtain ⟨own,mem,_⟩ := ((cat a).foot x).1.used l z
  have labels := a.folios.correspon.labels
  have ml : l∈List.range (grand u) := labels ▸ mem
  cases p : s.desk.s.prev (s.desk.s.g.block x.val) with
  | none =>
    obtain ⟨e,me,sing,who⟩ := a.mounted.st.shortRoot x.property p
    have loc := ParitySenderReal.occurs ((who e me).mpr rfl)
    simp only [List.mem_singleton] at loc
    have paid := (a.roots _ me sing).2 x.val (loc.imp Eq.symm Eq.symm)
    have foot := ((cat a).foot x).2
    rw [p,Book.input,labels] at foot
    have eq := ParityPriceDigits.inject sc _ _ (foot.symm.trans paid)
    have b := smallPiece s.desk.shelf.B x.val
    have same := ParityRoute.recover ((cat a).foot x).1.small b b b _ (by rw [eq]) l ml
    rw [show (cat a).part x l = ForestPlain.piece s.desk.shelf.B x.val l by omega]
    exact piece _ _ _
  | some r =>
    have no : ParityGrowth.source s.desk.shelf.B l ≠ true := by
      intro si
      have st := a.mounted.st
      have mt : ParityCode.pair l ∈ PortChart.Exit.graph u :=
        PortLaunch.fullPair a.even (List.mem_range.mp ml)
      have e := (st.escrow.toNetwork.sourceRole st.armed.ready.table st.armed.ready.side
        st.plain a.mounted.free mt si).2.2
      change s.desk.s.prev (s.desk.s.g.block (2*l))=none at e
      change s.desk.s.owner l = s.desk.s.g.block x.val at own
      rw [←a.folios.correspon.owner l ml,own,p] at e
      contradiction
    obtain ⟨n,on,_,normal,key⟩ := (cat a).sameSlot
      (show s.desk.s.At (s.desk.s.g.block x.val) x.val from ⟨x.property,rfl⟩)
    rw [key x rfl] at z ⊢
    have e := ((normal (by rw [p];simp) x.val ((on _).mpr ⟨x.property,rfl⟩)).used l z).2.2
    rw [e,a.folios.correspon.sign,near,mid,ite_eq_right no]
    unfold ForestLine.coeff ParityGrowth.sign
    split <;> decide

theorem common (x : s.desk.s.Sender) (l : Nat) :
    near s.desk.shelf.B l ((cat a).tree.digit x l) := by
  let h := cat a
  refine h.tree.along (fun y => near s.desk.shelf.B l (h.tree.digit y l)) ?_ ?_ x
  · intro y hp
    rw [h.tree.atRoot hp]
    exact localNear a _ _
  intro y r hp ih
  by_cases hi : h.tree.owns (h.tree.unit y) l
  · rw [h.tree.here y l hi]
    exact localNear a _ _
  rw [h.tree.inheritDigit hp hi]
  exact ih

theorem across (x y : s.desk.s.Sender) (l : Nat) :
    -2 ≤ (cat a).tree.digit x l - (cat a).tree.digit y l ∧
      (cat a).tree.digit x l - (cat a).tree.digit y l ≤ 2 := by
  have hx := common a x l
  have hy := common a y l
  unfold near at hx hy
  omega

/-- Uniform saving price: the same clocks are used by all three senders.
No coincidence, ancestry, or orientation assumption on the third one. -/
theorem save (x y z : s.desk.s.Sender)
    (hit : s.desk.s.g.h x.val + s.desk.s.g.h y.val = 0) :
    ∃ f, Tagged sc (List.range (grand u)) (s.desk.s.g.h z.val) f ∧
      ∀ l, -4 ≤ f l ∧ f l ≤ 4 := by
  let s0 := s.desk.s
  have rep (i : s0.Sender) :
      Enc sc (s0.g.h i.val-s0.origin) (code ((cat a).tree.digit i) s0.ls) :=
    (cat a).tree.encode (cat a).equation i
  have h := joined (joined (rep z) (rep z)) (negative (joined (rep x) (rep y)))
  change s0.g.h x.val + s0.g.h y.val=0 at hit
  rw [show s0.g.h z.val-s0.origin + (s0.g.h z.val-s0.origin) +
      -((s0.g.h x.val-s0.origin)+(s0.g.h y.val-s0.origin)) = s0.g.h z.val + s0.g.h z.val
      by grind only] at h
  have labs : s0.ls=List.range (grand u) := a.folios.correspon.labels
  rw [labs] at h
  exact ⟨_,h,fun l => by have := across a z x l;have := across a z y l;omega⟩

open WordTags WordRadixTrace

/-- A common origin vector is normalized after adding the public midpoint,
then the midpoint is subtracted back. Even if one endpoint is at -16 or
+16, all mixed sums are radix-safe for idle labels of magnitude ≤13. -/
theorem mixed (x : s.desk.s.Sender) (j : Nat) (o v : Nat→Int)
    (origin : Tagged sc s.desk.s.ls s.desk.s.origin o)
    (rest : Tagged sc s.desk.s.ls (s.desk.s.g.h j) v)
    (aligned : ∀ l, -16 ≤ o l+mid s.desk.shelf.B l ∧ o l+mid s.desk.shelf.B l ≤ 16)
    (small : ∀ l, -13 ≤ v l ∧ v l ≤ 13) :
    let d := fun l => o l + ((cat a).tree.digit x l + (cat a).tree.digit x l) + v l
    Tagged sc s.desk.s.ls (s.desk.s.g.h x.val+s.desk.s.g.h j) d ∧
    (∀ l, -31 ≤ d l ∧ d l ≤ 31) ∧ small32 d s.desk.s.ls.reverse := by
  intro d
  have point (l : Nat) : -31 ≤ d l ∧ d l ≤ 31 := by
    have h := common a x l
    unfold near at h
    have := aligned l;have := small l
    unfold d;omega
  have send : Enc sc (s.desk.s.g.h x.val-s.desk.s.origin)
      (code ((cat a).tree.digit x) s.desk.s.ls) := (cat a).tree.encode (cat a).equation x
  have h := joined (joined origin (joined send send)) rest
  rw [show s.desk.s.origin+s.desk.s.origin+
      ((s.desk.s.g.h x.val-s.desk.s.origin)+(s.desk.s.g.h x.val-s.desk.s.origin))+
      (s.desk.s.g.h j+s.desk.s.g.h j)=
      (s.desk.s.g.h x.val+s.desk.s.g.h j)+(s.desk.s.g.h x.val+s.desk.s.g.h j)
      by grind only] at h
  exact ⟨h,point,fun l _ => by have := point l;omega⟩

#print axioms save
#print axioms mixed
#print axioms common
#print axioms across
end Signed
end WordRelative
