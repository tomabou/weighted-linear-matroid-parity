import WordCoupon
/-! Support for raw price slope changes. Charge losses by affected *old*
blocks; newly exposed labels are not scanned in the proof of this bound. -/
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


def Blocks (s v : Frontline F P) (L : List Nat) :=
  ∀i∈s.desk.shelf.axes,raw s i≠.idle → s.desk.s.g.block i∉L →
    i∈v.desk.shelf.axes ∧ raw v i=raw s i

def Local (s v : Frontline F P) (cost : Nat) := ∃ L,L.length≤cost ∧ Blocks s v L

theorem sameRaw (r : v.desk.s.g.role i=s.desk.s.g.role i)
    (m : v.mark (v.desk.s.g.block i)=s.mark (s.desk.s.g.block i)) :
    raw v i=raw s i := by
  unfold raw
  rw [m]
  cases s.mark (s.desk.s.g.block i) with
  | none => exact r
  | some d => by_cases e : i=d; · simp [←e,r]
              simp [e]

theorem role (r : raw s i≠.idle) : s.desk.s.g.role i≠.idle := by
  intro b
  apply r
  unfold raw
  cases s.mark (s.desk.s.g.block i) with
  | none => exact b
  | some d => by_cases e : i=d; · simp [←e,b]
              simp [e]

theorem latchAt (fr : s.desk.shelf.Fresh (s.desk.tag c t d)) (axis : i∈s.desk.shelf.axes)
    (out : s.desk.s.g.block i∉c.keys s.desk.s.g.block)
    (notTip : s.desk.s.g.block i≠s.desk.s.tipKey c) :
    i∈(latch s c t d).desk.shelf.axes ∧ raw (latch s c t d) i=raw s i := by
  have nd : ¬(i=t ∨ i=d) := not_or.mpr (Shelf.freed fr axis)
  have off : ¬s.desk.s.activeKey c (s.desk.s.g.block i) := out
  have key : (latch s c t d).desk.s.g.block i=s.desk.s.g.block i := by
    change (s.desk.s.fold c t d).g.block i=_
    simp only [Book.fold,ite_eq_right nd,Cutout.fuse,ite_eq_right out]
  refine ⟨Shelf.axisRead.mpr (.inl axis),sameRaw ?_ ?_⟩
  · change (s.desk.s.fold c t d).g.role i=_
    simp only [Book.fold,ite_eq_right nd,ite_eq_right off]
  rw [key]
  simp only [latch,Desk.Response.next,ite_eq_right notTip,ite_eq_right off]

theorem rise (i j : Nat) {n : Nat} (p : 1≤n) : Local s (s.rising i j) n := by
  refine ⟨[s.desk.s.g.block j],p,?_⟩
  intro x m _ off
  exact ⟨m,sameRaw (ite_eq_right (fun e=>off (List.mem_singleton.mpr e))) rfl⟩

theorem fuse (h : Station sc u s w) (hit : s.desk.meet=some (i,j))
    (same : s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr : s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t d))
    (paid : Priced s w (w.fuse s i j t d) D E) :
    ∃n, Local s (s.fuseAt i j t d) n ∧ reward D+n≤reward E+1 := by
  let c := s.desk.indexedFork i j
  have live := h.armed.ready.live
  obtain ⟨r,stem⟩ := h.plain.indexed live hit same
  unfold Priced Books.fuse at paid
  unfold Frontline.fuseAt
  dsimp only at paid ⊢
  cases eq : s.desk.route s.mark (s.desk.indexedFork i j) with
  | scrub y r =>
    simp only [eq,Books.respond,ite_true] at paid
    exact ⟨0,⟨[],Nat.le_refl _,fun _ m _ _=>⟨m,rfl⟩⟩,by omega⟩
  | swing y r =>
    simp only [eq,Books.respond,ite_true] at paid
    refine ⟨1,⟨[s.desk.s.g.block y],Nat.le_refl _,?_⟩,by omega⟩
    intro x m _ off
    exact ⟨m,sameRaw (ite_eq_right (fun e=>off (List.mem_singleton.mpr e))) rfl⟩
  | fuse =>
    have ne : (w.folder s.desk (s.desk.indexedFork i j) t d).cs ≠ w.cs := by
      simp [Books.folder,stem,Books.attach]
    simp only [eq,Books.respond,ite_eq_right ne] at paid
    have e := paid i j hit
    refine ⟨(c.keys s.desk.s.g.block).length,⟨_,Nat.le_refl _,?_⟩,by unfold c;omega⟩
    intro x m _ off
    exact latchAt fr m off (fun z=>off (z.symm ▸ (live.forkRead hit same).leader))

theorem edit (h : Station sc u s w) (sel : s.next=some v)
    (paid : Priced s w (w.next s) D E) :
    ∃n, Local s v n ∧ reward D+n≤reward E+1 := by
  unfold Frontline.next at sel
  cases yes : s.desk.meet with
  | none =>
    simp only [yes] at sel
    simp only [Priced,Books.next,yes,ite_true] at paid
    cases z : s.desk.discover with
    | none => simp [z] at sel
    | some p =>
      obtain ⟨i,j⟩ := p
      simp only [z,Option.some.injEq] at sel
      subst v
      exact ⟨1,rise i j (Nat.le_refl _),by omega⟩
  | some p =>
    obtain ⟨i,j⟩ := p
    simp only [yes] at sel
    simp only [Books.next,yes] at paid
    split at sel
    next same =>
      rw [←Option.some.inj sel]
      exact fuse h yes same (s.desk.fresh _) paid
    contradiction

#print axioms edit
end WordOrbit.Raw

