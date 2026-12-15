import PortChartRoundProtect
import PortChartSweepWeather
/-! The price-zero barrier in a signed phase is localized at its actual
birth key. A reversed third unit may still exist, so global Forward is
not an admissible assumption here. -/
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


def Defended (s:Frontline F P) (w:Books P) : Prop :=
  w.paidAll ∨ ∃i j,FenceAt s.desk i j ∧
    (s.desk.s.g.block i=s.desk.s.g.block j →
      ∃d,s.mark (s.desk.s.g.block i)=some d ∧ s.desk.s.g.role d=.minus)

theorem Defended.created (plan:s.desk.s.Plan c t d)
    (sx:s.desk.s.candidate i=true) (sy:s.desk.s.candidate j=true)
    (out:ParityGuard.Outside s.desk.s.g i j) (stem:s.desk.s.before c=some r)
    (hit:FenceAt (s.desk.clip c t d) i j) :
    Defended (latch s c t d) (w.folder s.desk c t d) := by
  refine .inr ⟨i,j,hit,?_⟩
  intro same
  change (s.desk.s.fold c t d).g.block i=(s.desk.s.fold c t d).g.block j at same
  have kx : (s.desk.s.fold c t d).g.block i=s.desk.s.tipKey c := by
    rw [plan.oldKey sx,plan.oldKey sy] at same
    rw [plan.oldKey sx]
    by_cases hi : s.desk.s.g.block i∈c.keys s.desk.s.g.block
    · exact Book.fused hi
    by_cases hj : s.desk.s.g.block j∈c.keys s.desk.s.g.block
    · exact same.trans (Book.fused hj)
    exact False.elim (out (by simpa only [Cutout.fuse,ite_eq_right hi,ite_eq_right hj] using same))
  refine ⟨d,?_,?_⟩
  · change Desk.Response.fuse.next s.desk c d s.mark ((s.desk.s.fold c t d).g.block i)=some d
    rw [kx]
    exact Band.put (a:=s.desk) (c:=c) stem s.mark d
  change (s.desk.s.fold c t d).g.role d=.minus
  simp [Book.fold]

theorem Defended.awake (old:Defended s w) (h:Station sc u s w)
    (hit:s.desk.discover=some (i,j)) : Defended (s.rising i j) w := by
  rcases old with all|⟨x,y,f,mark⟩
  · exact .inl all
  have v:=h.armed.ready.live
  obtain ⟨_,_,idle,_,edge⟩:=v.discovered hit
  have mj:=(Shelf.places v.sparse edge).2
  refine .inr ⟨x,y,f.wake v mj idle i _,?_⟩
  intro same
  obtain ⟨m,key,dead⟩:=mark same
  have diff:=v.idle _ mj idle _ f.left
  have off:s.desk.s.g.block m≠s.desk.s.g.block j:=
    fun e=>diff ((h.escrow.toNetwork.marks _ _ key).2.1.symm.trans e)
  exact ⟨m,key,(Desk.Discovery.off (p:=s.pool j) (x:=i) off).1.trans dead⟩

theorem Defended.join (h:Station sc u s w) (season:Season s w)
    (hit:s.desk.meet=some (i,j)) (same:s.desk.ancestorAt i=s.desk.ancestorAt j)
    (fr:s.desk.shelf.Fresh (s.desk.tag (s.desk.indexedFork i j) t d)) :
    Defended (s.fuseAt i j t d) (w.fuse s i j t d) := by
  let c:=s.desk.indexedFork i j
  have v:=h.armed.ready.live
  have f:=v.forkRead hit same
  have all:=season.atMeet v hit
  change Defended ⟨(s.desk.route s.mark c).apply s.desk c t d,
    (s.desk.route s.mark c).next s.desk c d s.mark,s.pool⟩
    (w.respond s.desk c t d (s.desk.route s.mark c))
  cases s.desk.route s.mark c with
  | scrub | swing => exact .inl all
  | fuse =>
    obtain ⟨r,stem⟩:=h.plain.normal v f (v.found hit).2.2
    have str:=(v.found hit).1
    exact Defended.created (s:=s) (v.book.plan (b:=v.family) rfl rfl f (v.free fr))
      (v.book.candidate str.2.1) (v.book.candidate str.2.2) str.1 stem (FenceAt.folded v hit f fr)

theorem Defended.next (old:Defended s w) (a:RoundState sc u s w routes storage)
    (e:s.next=some z) : Defended z (w.next s) := by
  unfold Frontline.next at e
  unfold Books.next
  cases m : s.desk.meet with
  | none =>
    rw [m] at e
    cases q : s.desk.discover with
    | none => simp [q] at e
    | some pair =>
      obtain ⟨i,j⟩ := pair
      simp only [q,Option.some.injEq] at e
      subst z
      exact old.awake a.mounted.st q
  | some pair =>
    obtain ⟨i,j⟩ := pair
    rw [m] at e
    by_cases same : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left same,Option.some.injEq] at e
      subst z
      exact Defended.join a.mounted.st a.season m same (s.desk.fresh _)
    simp [same] at e

theorem RoundState.Release.defended {a:RoundState sc u s w routes storage}
    (v:Release a l δ t d k q) : Defended q.result.front q.result.book := by
  obtain ⟨pre,r,y,legs,app,tree,out,_,_,_,cold,hot⟩:=v.split.detail
  cases use:q.result.spent with
  | false =>
    obtain ⟨sf,books,_⟩:=cold use
    rw [sf,books]
    exact .inl v.paid
  | true =>
    obtain ⟨signal,st,fr,sf,books,_⟩:=hot use
    rw [sf,books]
    have f:=app.corner
    exact Defended.created (s:=pre) (f.book.plan (b:=f.family) rfl rfl tree (f.free fr))
      (f.book.candidate (finish tree.left)) (f.book.candidate (finish tree.right))
      out st (FenceAt.unsealed f tree fr out signal.1)

#print axioms Defended.created
#print axioms Defended.awake
#print axioms Defended.join
#print axioms Defended.next
#print axioms RoundState.Release.defended
end PortChart.Exit
