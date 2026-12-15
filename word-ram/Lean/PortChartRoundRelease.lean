import PortChartRoundState

/-! A simultaneous deadline/contact goes through the **selected** retirement.
The recomputed word table, marked basis, erased key, possible reclip,
and the ledger debit are all explicit in the returned receipt. -/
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


namespace RoundState
local notation "Notes" => signedNotes s.desk s.mark (indexWords s w storage)

structure Release (a : RoundState sc u s w routes storage)
    (l : Log F P) (δ : Lex P) (t d k : Nat) (q : Pocket F P) : Prop where
  mature : Mature s w δ k
  selected : w.winner s.desk s.mark=some k
  zero : (w.tick s.desk s.mark δ).q k=0
  unique : ∀j,(w.tick s.desk s.mark δ).q j=0 → j∈w.cs → j=k
  paid : (forgetKey (w.tick s.desk s.mark δ) k).paidAll
  cash : a.mounted.st.pull l (Notes) routes δ t d=some q
  paidOut : a.mounted.st.disburse l (Notes) routes δ t d=some q.result
  sound : q.result.Sound sc u l δ
  split : q.Split sc u (forgetKey (w.tick s.desk s.mark δ) k) routes t d
  indexed : q.Indexed sc u (forgetKey (w.tick s.desk s.mark δ) k) routes
  sameBasis : q.result.front.desk.shelf.B=s.desk.shelf.B
  state : RoundState sc u q.result.front q.result.book q.pages
    (a.mounted.st.refill l routes δ t storage)
  credit : q.result.front.desk.stock≤s.desk.stock + (2*q.result.kids.length+1)
  edits : Adjust sc (l.tick δ) q.result.log

variable (a : RoundState sc u s w routes storage)
include a

theorem release (same : l.desk=s.desk) (closed : Closed s.desk.s.g s.desk.shelf.M)
    (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ)
    (cap : w.cap s.desk s.mark=some (δ+δ))
    (names : ∀v,a.mounted.st.disburse l (Notes) routes δ t d=some v →
      v.spent=true →l.FreePair t d) :
    ∃k q,Release a l δ t d k q := by
  have h:=a.mounted.st
  obtain ⟨k,mk,sel,fall,zero,q,took,out,ok,split,indexed,loaded⟩:=
    h.pullArchive a.even routes same a.mounted.free a.mounted.stock closed timed pos
      a.folios a.both a.prior cap names
  obtain ⟨j,win,mature,paid,unique⟩:=h.residualPrice a.even a.mounted.stock.cab
    closed timed pos a.folios a.live.listed cap
  have jk : j=k:=Option.some.inj (win.symm.trans sel)
  subst j
  obtain ⟨basis,roots⟩:=a.roots.pull h a.even a.mounted.free closed timed pos
    same took (names _ out)
  obtain ⟨period,live⟩:=split.charges paid
  have escorts:=a.escorts.release h mk fall split
  have next : RoundState sc u q.result.front q.result.book q.pages (h.refill l routes δ t storage) :=
    ⟨⟨ok.mounted,a.even,roots,indexed.folios,indexed.both,loaded,escorts,period⟩,live⟩
  refine ⟨k,q,mature,sel,zero,unique,paid,took,out,ok,split,indexed,basis,next,?_,ok.fees.history⟩
  rw [←same]
  exact ok.fees.debit

theorem releaseFresh (same : l.desk=s.desk) (closed : Closed s.desk.s.g s.desk.shelf.M)
    (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ)
    (cap : w.cap s.desk s.mark=some (δ+δ)) (names : l.FreePair t d) :
    ∃k q,Release a l δ t d k q :=
  a.release same closed timed pos cap (fun _ _ _=>names)

#print axioms release
#print axioms releaseFresh
end RoundState

end PortChart.Exit
