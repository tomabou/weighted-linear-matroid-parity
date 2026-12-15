import WordSourceAll
import WordPriceMass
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
namespace Main
open WordSize Reopen.Gauge.Heritage

open ParityShieldPort (depth)
open PortChart.Exit (graph)
variable {π : WordSize.Axis (Lex P)} {S : Nat} {L : List Nat}

theorem shallow (off : ∀ k∈w.cs,w.sets k i=false) :
    depth w.sets w.q w.cs i = 0 := by
  suffices a : ∀ L : List Nat, L ⊆ w.cs → depth w.sets w.q L i = 0 from a _ (fun _ p => p)
  intro L
  induction L with
  | nil => intro _;rfl
  | cons k L ih =>
    intro m
    rw [depth,off k (m List.mem_cons_self),ih (fun _ p => m (List.mem_cons_of_mem _ p))]
    simp;grind

theorem billOfSlice (a : RoundInvariant sc u s w routes storage) (wt : Weight π S sc u)
    (mk : k∈w.cs) (p : Slice u s w k L) :
    π.Whole (grand u*S) (price w.p (Slice.reals u w k L)) := by
  have st := a.mounted.st
  have nd : (ends (graph u)).Nodup := by
    rw [PortChart.Exit.graph,PortController.fullLabels u a.even];exact List.nodup_range
  rw [←lengthGraph a.even,←totalPortion w.p (L:=Slice.reals u w k L)
    (nd.filter _) nd (List.filter_sublist.subset)]
  apply Axis.Whole.total
  intro e m
  have q := p.whole m
  by_cases yes : e.1∈Slice.reals u w k L
  · rw [portion,ite_eq_left yes,ite_eq_left (q.mp yes)]
    rcases equalLine st m (p.nonsplit st mk a.mounted.free m yes) with eq|eq
    · rw [eq];exact wt _ m
    rw [eq];exact (wt _ m).neg
  rw [portion,ite_eq_right yes,ite_eq_right (mt q.mpr yes)]
  rw [show (0:Lex P)+0=0 by grind]
  exact ⟨0,π.zero,Nat.zero_le _⟩

theorem markedCharge (a : RoundInvariant sc u s w routes storage) (wt : Weight π S sc u)
    (mi : s.desk.s.candidate i=true)
    (md : s.desk.s.candidate d=true)
    (on : s.mark (s.desk.s.g.block i)=some d) (ne : i≠d) :
    π.Whole (grand u*S) (s.desk.s.g.h i+s.desk.s.g.h d) := by
  have st := a.mounted.st
  obtain ⟨k,mk,who,_⟩ := st.ports.top _ _ on
  have naked := (st.escrow.marks _ _ on).2.2
  have eq : d=w.stalk k := by
    have diff := (st.escrow.own k mk k mk).mpr rfl
    have off := naked k mk
    unfold Books.stalk
    split <;> grind
  have mem := a.prior.main.member i d (.inl mi) on ne k mk eq
  obtain ⟨v,_,inner⟩ := a.prior.main.stored k mk i mem
  obtain ⟨m,mat,_⟩ := v.only
  have p : Slice u s w k (storage k i) := ⟨v.nd,v.axis,inner,v.real,v.saved⟩
  have value := p.realFee st mk (Slice.docket st a.mounted.stock.cab) v.here mat
  have j := billOfSlice a wt mk p
  rw [←value] at j
  have wh : Gauge.start w k = -H w d := by
    rw [eq]
    rw [eq] at naked
    change -H w (w.stalk k) - (depth w.sets w.q w.cs (w.stalk k) +
      depth w.sets w.q w.cs (w.stalk k)) = _
    rw [shallow naked];grind
  rw [wh,show H w i - -H w d = H w i + H w d by grind] at j
  rw [st.escrow.ledger.prices i mi,st.escrow.ledger.prices d md]
  exact j


theorem bareCharge (a : RoundInvariant sc u s w routes storage) (wt : Weight π S sc u)
    (mi : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (off : s.mark (s.desk.s.g.block i)=none) :
    π.Whole S (s.desk.s.g.h i + s.desk.s.g.h (s.desk.s.entry i)) := by
  have st := a.mounted.st
  have v := st.armed.ready.live
  obtain ⟨e,m,tiny⟩ := st.plain.tiny _ (v.live mi) off
  have im := (tiny _ (v.live mi)).mp rfl
  have gate := v.book.entrance mi pr
  have gm : s.desk.s.entry i=e.1 ∨ s.desk.s.entry i=e.2 :=
    (tiny _ (v.bound _ gate.1)).mp gate.2
  have neg : s.desk.s.g.role (s.desk.s.entry i)≠.plus := (v.book.parent _ _ mi pr).2.2.1
  have ne : i≠s.desk.s.entry i := fun e => neg (e ▸ mi)
  have both := Bool.eq_false_iff.mpr (fun one => neg (a.present.speaking m one _ gm))
  have gm' : s.mark (s.desk.s.g.block (s.desk.s.entry i))=none := (congrArg s.mark gate.2).trans off
  have empty (d : Nat) (md : s.mark (s.desk.s.g.block d)=none) (on : s.desk.s.candidate d=true) :
      s.desk.s.g.h d=w.p d := by
    rw [st.escrow.ledger.prices _ on,ParityProgressWitness.height,
      shallow (fun _ p => st.ports.unmarked st.escrow.toNetwork md p)]
    grind
  rw [empty _ off (v.book.candidate mi),empty _ gm' gate.1,
    show w.p i+w.p (s.desk.s.entry i)=w.p e.1+w.p e.2 by grind]
  rcases equalLine st m both with eq|eq
  · rw [eq];exact wt _ m
  rw [eq];exact (wt _ m).neg

theorem margin (g S : Nat) : S≤(g+1)*S ∧ g*S≤(g+1)*S := by rw [Nat.succ_mul];omega

theorem charge (a : RoundInvariant sc u s w routes storage) (wt : Weight π S sc u)
    (mi : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=some r) :
    π.Whole ((grand u+1)*S) (s.desk.s.g.h i - s.desk.s.g.h r) := by
  have st := a.mounted.st
  have v := st.armed.ready.live
  obtain ⟨_,_,neg,zero⟩ := v.book.parent _ _ mi pr
  change s.desk.s.g.role (s.desk.s.entry i)≠.plus at neg
  change s.desk.s.g.h r + s.desk.s.g.h (s.desk.s.entry i)=0 at zero
  have ne : i≠s.desk.s.entry i := fun e => neg (e ▸ mi)
  rw [show s.desk.s.g.h i - s.desk.s.g.h r =
    s.desk.s.g.h i + s.desk.s.g.h (s.desk.s.entry i) by grind only]
  cases e : s.mark (s.desk.s.g.block i) with
  | none => exact (bareCharge a wt mi pr e).mono (margin _ _).1
  | some d =>
    have f := st.armed.ready.active i r mi pr
    rw [e] at f
    have im := v.book.candidate mi
    have gm := v.book.entrance mi pr
    apply Axis.Whole.mono _ (margin _ _).2
    rcases f.2 with eq|⟨eq,_⟩
    · subst d
      exact markedCharge a wt im gm.1 e ne
    subst d
    rw [Lean.Grind.AddCommMonoid.add_comm]
    exact markedCharge a wt gm.1 im ((congrArg s.mark gm.2).trans e) (Ne.symm ne)


/-- All sender offsets are integral by actual ancestral charge, even when
the active stalk is reversed. The rank itself need not be small: each
strict ancestor deletes a different live endpoint from a finite list. -/
theorem senders (a : RoundInvariant sc u s w routes storage) (wt : Weight π S sc u)
    (root : Tether π S u s) : Senders π ((s.desk.shelf.axes.length+1)*((grand u+1)*S)) s.desk := by
  let rank := fun i => s.desk.s.depth (s.desk.s.g.block i)
  let B := (grand u+1)*S
  have st := a.mounted.st
  have v := st.armed.ready.live
  suffices aux : ∀ (n : Nat) (L : List Nat), L.length ≤ n →
      ∀ i, s.desk.s.g.role i=.plus →
      (∀ r, s.desk.s.g.role r=.plus → rank r ≤ rank i → r∈L) →
      π.Whole ((n+1)*B) (s.desk.s.g.h i - s.desk.s.origin) by
    exact fun i m => aux _ s.desk.shelf.axes (Nat.le_refl _) i m (fun _ t _ => v.live t)
  intro n
  induction n with
  | zero =>
    intro L bound i m contains
    have : i∈L := contains i m (Nat.le_refl _)
    rw [List.length_eq_zero_iff.mp (by omega : L.length=0)] at this
    contradiction
  | succ n ih =>
    intro L bound i m contains
    cases p : s.desk.s.prev (s.desk.s.g.block i) with
    | none =>
      obtain ⟨e,me,sing,who⟩ := st.shortRoot m p
      have loc := ParitySenderReal.occurs ((who e me).mpr rfl)
      simp only [List.mem_singleton] at loc
      apply (root e me sing i (loc.imp Eq.symm Eq.symm)).mono
      exact Nat.le_trans (margin _ _).1 (margin _ _).1
    | some r =>
      obtain ⟨mr,sm,_,_⟩ := v.book.parent _ _ m p
      change rank r<rank i at sm
      have mi := contains i m (Nat.le_refl _)
      have le : (L.erase i).length ≤ n := by rw [List.length_erase_of_mem mi];omega
      have up := ih (L.erase i) le r mr (by
        intro j mj lt
        have ne : j≠i := by intro e;subst j;omega
        exact (List.mem_erase_of_ne ne).mpr (contains j mj (by omega)))
      have h := up.add (charge a wt m p)
      rw [show s.desk.s.g.h r - s.desk.s.origin + (s.desk.s.g.h i - s.desk.s.g.h r) =
        s.desk.s.g.h i - s.desk.s.origin by grind only] at h
      rw [Nat.succ_mul]
      exact h

#print axioms markedCharge
#print axioms charge
#print axioms senders
end Main
end WordRelative
