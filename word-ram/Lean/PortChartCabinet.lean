import PortChartIsolation
import PortChartMotionJourney

/-!
# Direct same-time pivots preserve every old gate

The marked donor is outside every old mask. A change at a tip
therefore requires the donor to be the complementary bud of this
very cut. But then the target lies inside the cut, so no entry in
the protected crossing can change. This argument also covers a
reverse unary event with the receiving orientation flipped.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

variable {b t r l : Nat} {c : Cutout}

theorem Ports.donor (z : Ports a mark w) (h : Network u a mark w)
    (m : k∈w.cs) (mb : mark (a.s.g.block i)=some b) (mi : i∈a.shelf.axes)
    (ne : i≠b) (e : b=(w.link k).1 ∨ b=(w.link k).2) :
    w.sets k i=true := by
  obtain ⟨l,ml,_,mask⟩ := z.top _ _ mb
  obtain ⟨_,block,bare⟩ := h.marks _ _ mb
  have arms := h.inner k m
  have left : a.s.g.block (w.link k).1=a.s.g.block i := by grind
  have live := h.tipData m
  have top : w.sets l (w.tip k)=true := by
    apply (mask _ live.1).mpr
    refine ⟨?_,?_⟩
    · unfold Books.tip
      split <;> grind
    · intro q
      exact Bool.false_ne_true ((bare k m).symm.trans (q ▸ live.2))
  have eq : l=k := by
    apply (h.own l ml k m).mp
    have off := bare l ml
    unfold Books.tip at top
    split at top <;> grind
  subst l
  exact (mask _ mi).mpr ⟨rfl,ne⟩

open ParityProjection
variable [Field F]

theorem ProtectedLinks.sheared {op : Op Nat}
    (p : ProtectedLinks a w) (z : Ports a mark w) (h : Network u a mark w)
    (sp : a.shelf.Sparse) (mb : mark (a.s.g.block op.y)=some op.d)
    (ne : op.y≠op.d) (out : a.s.g.block r ≠ a.s.g.block op.y)
    (contact : Touch a.shelf.M r op.y) (m : k∈w.cs) :
    SealedAt (perform a.shelf.M op) (w.sets k) (w.link k) := by
  have mi := (Shelf.places sp contact).2
  have notTip : w.tip k≠op.y := by
    intro eq
    have hit : Touch a.shelf.M (w.tip k) r := eq.symm ▸ contact.symm
    exact out ((p.enclosed h sp m _ hit).symm.trans (congrArg a.s.g.block eq))
  obtain ⟨v,sep⟩ := p k m
  have diff := (h.own k m k m).mpr rfl
  have off := (h.marks _ _ mb).2.2 k m
  unfold Books.tip at notTip
  unfold SealedAt
  cases s : w.sets k (w.link k).1 with
  | true =>
    rw [ite_eq_left s] at notTip sep
    rw [ite_eq_left rfl]
    have exactOld (j : Nat) (oj : w.sets k j=false) :
        perform a.shelf.M op (w.link k).1 j = a.shelf.M (w.link k).1 j := by
      apply Classical.byContradiction
      intro nz
      obtain ⟨eq,hit⟩ := (ForestLine.CutShear.shifted nz).resolve_right (fun z=>notTip z.1)
      subst j
      exact Bool.false_ne_true (oj.symm.trans (z.donor h m mb mi ne (.inr (sep _ off hit))))
    exact ⟨by rw [exactOld _ (by grind)];exact v,
      fun j oj q=>sep j oj (by rw [←exactOld _ oj];exact q)⟩
  | false =>
    rw [ite_eq_right (by simp [s])] at notTip sep
    rw [ite_eq_right (by decide)]
    have exactOld (i : Nat) (oi : w.sets k i=false) :
        perform a.shelf.M op i (w.link k).2 = a.shelf.M i (w.link k).2 := by
      apply Classical.byContradiction
      intro nz
      obtain ⟨eq,hit⟩ := (ForestLine.CutShear.shifted nz).resolve_left (fun z=>notTip z.1)
      subst i
      exact Bool.false_ne_true (oi.symm.trans (z.donor h m mb mi ne (.inl (sep _ off hit))))
    exact ⟨by rw [exactOld _ s];exact v,
      fun i oi q=>sep i oi (by rw [←exactOld _ oi];exact q)⟩

variable [IntModule P] [LE P] {sc : Scalars P}

theorem ProtectedLinks.scrub (p : ProtectedLinks a w)
    (z : Ports a mark w) (h : Network u a mark w) (act : a.LiveState sc)
    (mb : mark (a.s.g.block i)=some (a.s.entry i)) (direct : a.Direct i r) :
    ProtectedLinks (a.scrub i r) w :=
  fun _ m => p.sheared (op:=a.clearOp i r) z h act.sparse mb
    (Desk.scrubDifferent act direct) (Desk.scrubOuter act direct) direct.hit m

theorem ProtectedLinks.swing (p : ProtectedLinks a w)
    (z : Ports a mark w) (h : Network u a mark w) (act : a.LiveState sc)
    (mb : mark (a.s.g.block i)=some i) (turn : a.s.Turning sc i r) :
    ProtectedLinks (a.swing i r) w := by
  have flag : mark (a.s.g.block (a.s.entry i))=some i := by rw [turn.marked.2];exact mb
  have ne : a.s.g.block r≠a.s.g.block (a.s.entry i) := by rw [turn.marked.2];exact turn.outer
  exact fun _ m => p.sheared (op:=a.operation i r) z h act.sparse flag
    turn.different ne (act.links _ _ turn.sends turn.parent) m

structure Cabinet (s : Frontline F P) (w : Books P) : Prop where
  top : Topology w
  kept : ProtectedLinks s.desk w

variable [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

#print axioms Ports.donor
#print axioms ProtectedLinks.sheared
#print axioms ProtectedLinks.scrub
#print axioms ProtectedLinks.swing
namespace Cabinet
variable (old : Cabinet s w)

omit [LE P] [LT P] [DecidableEq P] [DecidableEq F] [DecidableLE P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] [IntModule P] in
theorem empty (free : w.cs=[]) : Cabinet s w :=
  ⟨⟨by simp [Laminar,free],by simp [free]⟩,by simp [ProtectedLinks,free]⟩

include old

omit [DecidableEq P] [DecidableEq F] [DecidableLE P] [LT P] [LE P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem shift (δ : Lex P) : Cabinet (s.shift δ) (w.tick s.desk s.mark δ) :=
  ⟨⟨old.top.lam,old.top.order⟩,old.kept⟩

variable (g : Station sc u s w)
include g

theorem fuseAt (hit : s.desk.meet=some (i,j))
    (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t b)) :
    Cabinet (s.fuseAt i j t b) (w.fuse s i j t b) := by
  let c := s.desk.indexedFork i j
  have v := g.armed.ready
  have f := v.live.forkRead hit same
  have legal := v.live.routed v.active hit f
  have net := g.escrow.toNetwork
  refine ⟨old.top.respond net.loc fr _,?_⟩
  change ProtectedLinks
    ((s.desk.route s.mark c).apply s.desk c t b)
    (w.respond s.desk c t b (s.desk.route s.mark c))
  generalize route : s.desk.route s.mark c=response at *
  cases legal with
  | fuse _ => exact old.kept.folded net v.live (units:=v.live.family) rfl f fr
  | scrub direct _ =>
    exact old.kept.scrub g.ports net v.live (scrubEntry v.active route direct) direct
  | swing turn _ _ => exact old.kept.swing g.ports net v.live (Desk.swingRead route) turn

theorem next {z : Frontline F P} (e : s.next=some z) : Cabinet z (w.next s) := by
  unfold Frontline.next at e
  unfold Books.next
  cases m : s.desk.meet with
  | none =>
    rw [m] at e
    cases q : s.desk.discover with
    | none => simp [q] at e
    | some p =>
      obtain ⟨i,j⟩ := p
      simp only [q,Option.some.injEq] at e
      subst z
      exact ⟨old.top,old.kept⟩
  | some p =>
    obtain ⟨i,j⟩ := p
    rw [m] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst z
      exact old.fuseAt g m same (s.desk.fresh _)
    simp [same] at e

theorem loop (n : Nat) : Cabinet (Frontline.loop n s).last (Books.loop n s w) := by
  induction n generalizing s w with
  | zero => exact old
  | succ n ih =>
    rw [Frontline.loop,Books.loop]
    cases e : s.next with
    | none => exact old
    | some z => exact ih (old.next g e) (g.next e).1

theorem run : Cabinet s.run.last (w.run s) := old.loop g _

omit g in
theorem journey {z : Frontline F P} {v : Books P} (j : Journey sc u s w z v) :
    Cabinet z v := by
  induction j with
  | zero h e => exact old.next h e
  | move => exact old.shift _
  | refl => exact old
  | trans _ _ l r => exact r (l old)

omit [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem cards (data : d.Ports s.desk (w.wires s.desk))
    (pay : d.Traces s.desk (w.wires s.desk) (graph u)) (save : SavedWires s.desk w d) :
    Cards u s w d :=
  ⟨g.shield.openEdges,old.top,old.kept,data,pay,save⟩

#print axioms empty
#print axioms shift
#print axioms fuseAt
#print axioms next
#print axioms loop
#print axioms run
#print axioms journey
#print axioms cards
end Cabinet
end PortChart.Exit
