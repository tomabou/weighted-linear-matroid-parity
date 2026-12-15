import PortChartRoundRank
/-! Every individual non-clock response is charged. In particular a
direct projection is not a free operation; it uses the two-tick bonus
of the preceding unclean collision. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
open ParityDefect (defect)
open ParityBridge (Basis)
open PortPivot (normalized)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
open PortController (span)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {xs routes : Nat→List Nat} {h : Harvest F P} {i j : Nat} {storage : Nat→Nat→List Nat}
variable {z : Frontline F P} {b : Books P} {k t d : Nat} {δ : Lex P}
open ParityGuard (Closed)
open ParityGuard ParityBud ParitySenderTrack BoardCalendar
open Station (forgetKey)
variable {l : Log F P} {q : Pocket F P} {r : Nat} {c : Cutout}

open Sweeper (Pass Clear sweep order)
open Chronicle
open PortController (grand)
variable {L:List Nat} {D E:PortLedger.Record} {label tag:Nat→Nat}
namespace RoundState
open ParityLayout (dr dc ends_len split_dummy)


theorem closedTests (a:RoundState sc u s w routes storage)
    (closed:Closed s.desk.s.g s.desk.shelf.M) :
    s.desk.meet=none ∧ s.desk.discover=none := by
  have live:=a.mounted.st.armed.ready.live
  constructor
  · apply live.exactMeet.mpr
    intro x y px py out eq hit
    exact hit.elim (fun n=>n (closed _ _ out (.inl ⟨px,py⟩) eq))
      (fun n=>n (closed _ _ (Ne.symm out) (.inl ⟨py,px⟩) ((AddCommMonoid.add_comm _ _).trans eq)))
  cases q:s.desk.discover with
  | none=>rfl
  | some pair=>
    obtain ⟨x,y⟩:=pair
    obtain ⟨out,px,py,eq,hit⟩:=live.discovered q
    exact False.elim (hit.elim (fun n=>n (closed _ _ out (.inr (.inl ⟨px,py⟩)) eq))
      (fun n=>n (closed _ _ (Ne.symm out) (.inr (.inr ⟨py,px⟩)) ((AddCommMonoid.add_comm _ _).trans eq))))

theorem quietBonus (a:RoundState sc u s w routes storage)
    (closed:Closed s.desk.s.g s.desk.shelf.M) : bonus s=1 := by
  obtain ⟨e,d⟩:=a.closedTests closed
  simp [bonus,e,d]

theorem activeBonus (a:RoundState sc u s w routes storage)
    (openNow:¬Closed s.desk.s.g s.desk.shelf.M) (clean:Clear s) : bonus s=0 := by
  cases m:s.desk.meet with
  | some=>simp [bonus,m,clean]
  | none=>
    cases q:s.desk.discover with
    | none=>exact False.elim (openNow (a.mounted.st.armed.ready.live.closed m q))
    | some=>simp [bonus,m,q]

theorem noMeetBonus (no:s.desk.meet=none) : bonus s≤1 := by
  unfold bonus
  rw [no]
  change (if s.desk.discover.isSome then 0 else 1)≤1
  split <;> decide

theorem collision (h:Station sc u s w) (hit:s.desk.meet=some (i,j))
    (same:s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr:s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t d)) :
    (w.fuse s i j t d).cs≠w.cs ∨
      (cold (s.fuseAt i j t d) (w.fuse s i j t d)).length < (cold s w).length ∨ bonus s=2 := by
  let c:=s.desk.indexedFork i j
  have r:=h.armed.ready
  have f:=r.live.forkRead hit same
  have legal:=r.live.routed r.active hit f
  have post:=(h.fuseAt hit same fr).1
  change Station sc u ⟨(s.desk.route s.mark c).apply s.desk c t d,
    (s.desk.route s.mark c).next s.desk c d s.mark,s.pool⟩
    (w.respond s.desk c t d (s.desk.route s.mark c)) at post
  change (w.respond s.desk c t d (s.desk.route s.mark c)).cs≠w.cs ∨
    (cold ⟨(s.desk.route s.mark c).apply s.desk c t d,
      (s.desk.route s.mark c).next s.desk c d s.mark,s.pool⟩
      (w.respond s.desk c t d (s.desk.route s.mark c))).length<_ ∨ _
  generalize route : s.desk.route s.mark c=response at *
  cases legal with
  | fuse _ =>
    obtain ⟨y,stem⟩:=h.plain.normal r.live f (r.live.found hit).2.2
    left
    change (w.folder s.desk c t d).cs≠w.cs
    unfold Books.folder
    rw [show s.desk.s.before c=some y from stem]
    intro eq
    have len:(Desk.spare w.cs::w.cs).length=w.cs.length := congrArg List.length eq
    simp at len
  | swing turn _ _ =>
    exact .inr (.inl (coldSwing h (Desk.swingRead route) turn post))
  | scrub p _ =>
    have bad:¬Clear s:=fun clean=>
      clean _ _ ⟨p.plus,p.parent,scrubEntry r.active route p⟩ p.hit
    exact .inr (.inr (by simp [bonus,hit,bad]))

theorem joinDebit (a:RoundState sc u s w routes storage)
    (hit:s.desk.meet=some (i,j)) (same:s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr:s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t d))
    (size:issuances E≤2*grand u) (level:dust E=dust D)
    (nondecreasing:issuances D≤issuances E)
    (issued:(w.fuse s i j t d).cs≠w.cs→issuances E=issuances D+1) :
    rank u (s.fuseAt i j t d) (w.fuse s i j t d) E<rank u s w D := by
  obtain ⟨_,_,post,_,debit⟩:=a.fuseAt hit same fr
  have wait:(s.fuseAt i j t d).desk.waiting.length≤s.desk.waiting.length := by
    simp only [Desk.stock,hit,post,Option.isSome_some,Option.isSome_none,
      Bool.false_eq_true,↓reduceIte] at debit
    omega
  have m:=coldJoin a.mounted.st hit same fr
  rcases collision a.mounted.st hit same fr with act|turned|projection
  · have count:=issued act
    apply less
    unfold reserveRank
    omega
  · apply less
    unfold reserveRank
    omega
  have last:=noMeetBonus (s:=s.fuseAt i j t d) post
  unfold rank reserveRank
  omega

theorem growDebit (a:RoundState sc u s w routes storage)
    (no:s.desk.meet=none) (hit:s.desk.discover=some (i,j)) (level:dust E=dust D)
    (nondecreasing:issuances D≤issuances E) :
    rank u (s.rising i j) w E<rank u s w D := by
  have debit:=(a.rise no hit).2.2
  have wait:(s.rising i j).desk.waiting.length<s.desk.waiting.length := by
    simp only [Desk.stock,no,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at debit
    split at debit <;> omega
  have m:=coldRise a.mounted.st hit
  apply less
  unfold reserveRank
  omega

theorem nextDebit (a:RoundState sc u s w routes storage)
    (e:s.next=some z) (size:issuances E≤2*grand u) (level:dust E=dust D)
    (nondecreasing:issuances D≤issuances E)
    (issued:(w.next s).cs≠w.cs→issuances E=issuances D+1) :
    rank u z (w.next s) E<rank u s w D := by
  unfold Frontline.next at e
  unfold Books.next at issued ⊢
  cases m:s.desk.meet with
  | none=>
    rw [m] at e
    cases q:s.desk.discover with
    | none=>simp [q] at e
    | some pair=>
      obtain ⟨i,j⟩:=pair
      simp only [q,Option.some.injEq] at e
      subst z
      exact a.growDebit m q level nondecreasing
  | some pair=>
    obtain ⟨i,j⟩:=pair
    rw [m] at e
    by_cases same:s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst z
      exact a.joinDebit m same (s.desk.fresh _) size level nondecreasing (by rw [m] at issued;exact issued)
    simp [same] at e



theorem coldSweep (trail:Pass sc u w s L z) : cold z w=cold s w := by
  unfold cold
  rw [trail.structural.1,trail.structural.2.1]

theorem sweepDebit (a:RoundState sc u s w routes storage) (bar:Defended s w)
    (closed:Closed s.desk.s.g s.desk.shelf.M) (trail:Pass sc u w s (order s) z) :
    rank u z w D=rank u s w D := by
  unfold rank reserveRank
  rw [coldSweep trail,trail.wait,
    (a.swept bar trail).quietBonus (trail.fixedClosed closed),a.quietBonus closed]

variable {a:RoundState sc u s w routes storage}

theorem Advance.debit (g:Advance a δ) (clean:Clear s) :
    rank u (s.shift δ) (w.tick s.desk s.mark δ) D + 1=rank u s w D := by
  have wait:(s.shift δ).desk.waiting=s.desk.waiting:=rfl
  unfold rank reserveRank
  rw [g.state.activeBonus g.openNow (clean.shift δ),a.quietBonus g.event.closed,
    coldShift,wait]

theorem Release.debit (old:Release a l δ t d k q)
    (event:Trigger a δ) (same:l.desk=s.desk) (names:q.result.spent=true→l.FreePair t d)
    (paid:dust E+q.result.kids.length≤dust D) (mint:issuances D≤issuances E) :
    rank u q.result.front q.result.book E < rank u s w D := by
  have used:=old.coldLess event same names
  have wait:q.result.front.desk.waiting.length≤s.desk.waiting.length+q.result.kids.length:=by
    have charge:=old.credit
    have no:=(a.closedTests event.closed).1
    simp only [Desk.stock,no,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at charge
    split at charge <;> omega
  apply less
  unfold reserveRank
  omega

theorem preparation (a:RoundState sc u s w routes storage) (p:Active u s w D label)
    (old:Defended s w) (closed:Closed s.desk.s.g s.desk.shelf.M) :
    let z:=Sweeper.sweep s
    Pass sc u w s (order s) z ∧ Clear z ∧ (order s).length≤6*grand u ∧
    RoundState sc u z w routes storage ∧ Active u z w D label ∧ Defended z w ∧
    Closed z.desk.s.g z.desk.shelf.M ∧ z.desk.shelf.B=s.desk.shelf.B ∧
    rank u z w D=rank u s w D := by
  have live:=a.mounted.st.armed.ready.live
  have no:=live.missed (a.closedTests closed).1
  obtain ⟨trail,clean,len⟩:=Sweeper.doneOnce a.mounted.st no
  exact ⟨trail,clean,len.symm ▸ (a.bounded p).2,a.swept old trail,p.sweep trail,
    old.sweep trail,trail.fixedClosed closed,trail.structural.2.2.2.2.1,a.sweepDebit old closed trail⟩

theorem freshQueue (s:Frontline F P) :
    (BoardCalendar.init s.desk).FreePair s.desk.vacant (s.desk.vacant+1) := by
  refine ⟨fun m=>Nat.lt_irrefl _ (Desk.spareGt m),?_,by omega,rfl,rfl⟩
  intro m
  have lt:s.desk.vacant+1<s.desk.vacant:=Desk.spareGt m
  omega


#print axioms closedTests
#print axioms quietBonus
#print axioms activeBonus
#print axioms noMeetBonus
#print axioms collision
#print axioms joinDebit
#print axioms growDebit
#print axioms nextDebit
#print axioms coldSweep
#print axioms sweepDebit
#print axioms Advance.debit
#print axioms Release.debit
#print axioms preparation
#print axioms freshQueue
end RoundState
end PortChart.Exit
