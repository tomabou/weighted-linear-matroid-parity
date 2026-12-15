import WordPriceClock
namespace WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j x y k d l B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}

def Capital (π : Axis (Lex P)) (M : Nat) (a : Desk F P) (mark : Nat → Option Nat) (w : Books P) :=
  ∀ i∈a.shelf.axes, π.Small M (move (grade a mark i) (w.p i) a.s.origin)

theorem Capital.still (h : Capital π M a mark w) : Stationary π M a mark w := by
  intro i m fixed
  simpa only [fixed, move] using h i m

theorem Capital.raw (h : Capital π M a mark w) (o : π.Small B a.s.origin)
    (m : i∈a.shelf.axes) : π.Small (M+B) (w.p i) := by
  have f := h i m
  cases g : grade a mark i <;> rw [g,move] at f
  · have eq : w.p i = w.p i - a.s.origin + a.s.origin := by grind
    rw [eq]; exact f.add o
  · exact f.mono (by omega)
  · have eq : w.p i = w.p i + a.s.origin - a.s.origin := by grind
    rw [eq]; exact f.sub o

theorem Capital.bump (h : Capital π M a mark w) :
    Capital π M (a.bump δ) mark (w.tick a mark δ) := by
  intro i m
  have v : velocity a mark δ i=move (grade a mark i) 0 δ := by
    unfold velocity grade; cases mark (a.s.g.block i)
    · rfl
    simp only; split <;> rfl
  change π.Small M (move (grade a mark i) (w.p i+velocity a mark δ i) (a.s.origin-δ))
  rw [v,show move (grade a mark i) (w.p i+move (grade a mark i) 0 δ) (a.s.origin-δ)=
    move (grade a mark i) (w.p i) a.s.origin by cases grade a mark i <;> simp only [move] <;> grind]
  exact h i m

theorem sendOther (h : Station sc u s w)
    (my : y∈s.desk.shelf.axes) (iy : s.desk.s.g.role y=.idle)
    (mi : i∈s.desk.shelf.axes) (on : s.desk.s.g.block i=s.desk.s.g.block y)
    (openI : ∀ d,s.mark (s.desk.s.g.block i)=some d → i=d)
    (dif : i≠y) : (s.pool y).send y i := by
  obtain ⟨rest,role,tag⟩ := h.armed.ready.rest _ my iy
  unfold Roster.send
  cases key : s.mark (s.desk.s.g.block y) with
  | some d =>
    rw [key] at tag
    have stem := (openI d (by rw [on,key])).trans tag.2
    rw [ite_eq_right (fun e => dif (stem.trans e.symm))]
    exact stem
  | none =>
    obtain ⟨_,_,two⟩ := h.plain.tiny _ my key
    obtain ⟨x,mx⟩ := rest.active
    have notStem : x≠(s.pool y).stem := fun e => rest.apart (e ▸ mx)
    have sx := rest.live _ (.inr mx)
    have ss := rest.live _ (.inl rfl)
    have aa := (two _ my).mp rfl
    have bb := (two _ mi).mp on
    have cc := (two _ sx.1).mp sx.2
    have dd := (two _ ss.1).mp ss.2
    split
    · have : i=x := by grind
      exact this.symm ▸ mx
    grind

theorem Capital.woke (h : Station sc u s w)
    (active : s.desk.Discovery x y)
    (post : Station sc u (s.rising x y) w)
    (preS : Senders π S s.desk) (postS : Senders π S (s.rising x y).desk)
    (hM : Capital π M s.desk s.mark w) (wide : S+S ≤ M) :
    Capital π M (s.rising x y).desk (s.rising x y).mark w := by
  intro i m
  change i∈s.desk.shelf.axes at m
  by_cases openI : ∀ d,s.mark (s.desk.s.g.block i)=some d → i=d
  · have vis : ∀ k∈w.cs,w.sets k i=false := by
      cases key : s.mark (s.desk.s.g.block i) with
      | none => exact fun _ mk => h.ports.unmarked h.escrow.toNetwork key mk
      | some d =>
        have eq := openI _ key
        subst d
        exact (h.escrow.marks _ _ key).2.2
    have eq : grade (s.rising x y).desk s.mark i=(s.rising x y).desk.s.g.role i ∧
        grade s.desk s.mark i=s.desk.s.g.role i := by
      unfold grade; change (match s.mark (s.desk.s.g.block i) with
        | none => _
        | some d => if i=d then _ else _) = _ ∧ _
      cases key : s.mark (s.desk.s.g.block i) with
      | none => exact ⟨rfl,rfl⟩
      | some d => simp [openI _ key]
    change π.Small M (move (grade (s.rising x y).desk s.mark i) (w.p i) s.desk.s.origin)
    rw [eq.1]
    by_cases on : s.desk.s.g.block i=s.desk.s.g.block y
    · have my : y ∈ s.desk.shelf.axes := by
        rcases active.edge with r|r
        · exact List.mem_append_right _ (h.armed.ready.live.sparse.2 _ _ r).2
        exact List.mem_append_left _ (h.armed.ready.live.sparse.2 _ _ r).1
      have r : (s.rising x y).desk.s.g.role i =
          (if (s.pool y).send y i then .plus else .minus) := by
        simp only [Frontline.rising,Desk.wake,Book.wake,on,↓reduceIte]
      split at r
      · have due := (postS i r).small
        rw [post.escrow.ledger.prices _ (post.armed.ready.live.book.candidate r),uncovered vis] at due
        rw [r]
        exact due.mono wide
      · have same : i=y := Classical.byContradiction fun d => by
          have t := sendOther h my active.idle m on openI d
          contradiction
        subst i
        rw [r,move,←uncovered vis,←h.escrow.passive _ my active.idle]
        have tight := active.tight
        rw [show s.desk.s.g.h y + s.desk.s.origin=-(s.desk.s.g.h x-s.desk.s.origin) by grind only]
        exact (preS x active.send).small.neg.mono wide
    have r : (s.rising x y).desk.s.g.role i=s.desk.s.g.role i := by
      simp only [Frontline.rising,Desk.wake,Book.wake,on,↓reduceIte]
    rw [r,←eq.2]
    exact hM i m
  obtain ⟨d,key,diff⟩ := Classical.not_forall.mp openI |>.imp (fun _ p => Classical.not_imp.mp p)
  have old := hM _ m
  simpa only [grade,Frontline.rising,Desk.wake,Book.wake,key,ite_eq_right diff,move] using old
#print axioms Capital.woke
end WordSize


