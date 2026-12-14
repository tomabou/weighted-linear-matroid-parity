import PortChartRoundPrice
import PortChartContactPull
import BoardPagePull
/-! A charged collision leaves a fence against another collision at the
same clock, even when it is the exceptional unsealed forced recut. -/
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
variable {r : Nat} {c : Cutout}


structure RoundState (sc : Scalars P) (u : Input F P) (s : Frontline F P)
    (w : Books P) (routes : Nat→List Nat) (storage : Nat→Nat→List Nat) : Prop
    extends RoundInvariant sc u s w routes storage where
  live : LivePrice s w

theorem Compact.Renewed.state (a : Compact.Renewed sc u h routes storage) :
    RoundState sc u (Compact.next u h routes)
      (Compact.accounts (span u) (reserve h.board)) (Compact.routed (span u) h routes)
      (Compact.kept (span u) (reserve h.board) (h.reload sc u storage)) :=
  ⟨a.invariant,LivePrice.fromPaid a.ready.direct.paid⟩

theorem FenceAt.unsealed {a:Desk F P} {x y b:Nat} (v : a.Unsealed sc)
    (f : Fork v.family x y c) (fr : a.shelf.Fresh (a.tag c t b))
    (out : ParityGuard.Outside a.s.g x y) (e : a.s.g.h x+a.s.g.h y=0) :
    FenceAt (a.clip c t b) x y := by
  have str : Strong a.s.g x y:=⟨out,finish f.left,finish f.right⟩
  have plan := v.book.plan (b:=v.family) rfl rfl f (v.free fr)
  have cx := v.book.candidate str.2.1
  have cy := v.book.candidate str.2.2
  refine ⟨plan.retained v.book str.2.1,plan.retained v.book str.2.2,?_,?_,?_⟩
  · change (a.s.fold c t b).g.h x+(a.s.fold c t b).g.h y=0
    rw [plan.oldHeight cx,plan.oldHeight cy,e]
  · intro same r pr z live key
    have kx : (a.s.fold c t b).g.block x = a.s.tipKey c := by
      change (a.s.fold c t b).g.block x=(a.s.fold c t b).g.block y at same
      rw [plan.oldKey cx,plan.oldKey cy] at same
      rw [plan.oldKey cx]
      by_cases hx : a.s.g.block x∈c.keys a.s.g.block
      · exact Book.fused hx
      by_cases hy : a.s.g.block y∈c.keys a.s.g.block
      · exact same.trans (Book.fused hy)
      exact False.elim (str.1 (by simpa only [Cutout.fuse,ite_eq_right hx,ite_eq_right hy] using same))
    have k : (a.s.fold c t b).g.block z=a.s.tipKey c := key.trans kx
    have good := (plan.atLeader v.book z).mp ⟨live,k⟩
    change (a.s.fold c t b).prev ((a.s.fold c t b).g.block x) = some r at pr
    rw [kx] at pr
    have stem : a.s.before c=some r := by simpa [Book.fold] using pr
    exact v.cleared (u:=v.family) rfl f fr stem good.2.1 (v.bound _ good.1)
  intro neq
  change (a.s.fold c t b).g.block x ≠ (a.s.fold c t b).g.block y at neq
  rw [plan.oldKey cx,plan.oldKey cy] at neq
  rcases f.outlets str.1 with ⟨kx,ky⟩|⟨kx,stem⟩|⟨ky,stem⟩
  · exact False.elim (neq ((Book.fused kx).trans (Book.fused ky).symm))
  · exact fun z=>v.cleared (u:=v.family) rfl f fr stem kx (v.bound _ cx) z.symm
  exact v.cleared (u:=v.family) rfl f fr stem ky (v.bound _ cy)


theorem Pocket.Split.charges {q : Pocket F P} (p : q.Split sc u w routes t d)
    (all : w.paidAll) : Season q.result.front q.result.book ∧ LivePrice q.result.front q.result.book := by
  obtain ⟨pre,r,y,legs,app,tree,out,_,_,_,cold,hot⟩:=p.detail
  cases use:q.result.spent with
  | false =>
    obtain ⟨sf,books,_⟩:=cold use
    rw [sf,books]
    exact ⟨Season.fromPaid all,LivePrice.fromPaid all⟩
  | true =>
    obtain ⟨signal,st,fr,sf,books,_⟩:=hot use
    rw [sf,books]
    have paid := LivePrice.newCut st all t d
    exact ⟨paid.toSeason ⟨r,y,FenceAt.unsealed app.corner tree fr out signal.1⟩,paid⟩

variable (a : RoundState sc u s w routes storage)
include a

theorem RoundState.next (e : s.next=some z) :
    RoundState sc u z (w.next s) (Stack.update s w routes) (updateVolume s w storage) :=
  ⟨a.toRoundInvariant.next e,a.live.next a.mounted.st a.season e⟩

theorem RoundState.notZero : w.cap s.desk s.mark ≠ some 0 := by
  intro eq
  obtain ⟨k,due⟩:=a.mounted.st.atZero.mp eq
  exact a.live.noDue k due

theorem RoundState.shift (closed : Closed s.desk.s.g s.desk.shelf.M)
    (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ)
    (off : w.cap s.desk s.mark≠some (δ+δ)) :
    RoundState sc u (s.shift δ) (w.tick s.desk s.mark δ) routes storage := by
  have st:=a.mounted.st
  have stock:=a.mounted.stock
  have jny := Journey.move st closed timed pos
  have next:=st.advance closed timed pos
  have paid:=(a.live.listed.all st timed pos).mpr off
  exact ⟨⟨⟨next,jny.free a.mounted.free,
    ⟨stock.cab.shift δ,stock.vault.journey jny,stock.prior.journey jny,
      stock.mass.journey jny⟩⟩, a.even,a.roots.clock a.present δ,
    a.folios.clock st a.even stock.cab δ,a.both.journey jny,a.prior.clock st δ,
    a.escorts.tick s δ,Season.fromPaid paid⟩,LivePrice.fromPaid paid⟩

#print axioms Compact.Renewed.state
#print axioms FenceAt.unsealed
#print axioms Pocket.Split.charges
#print axioms RoundState.next
#print axioms RoundState.notZero
#print axioms RoundState.shift
end PortChart.Exit
