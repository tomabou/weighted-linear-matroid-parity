import PortRefreshTails
/-! The old gate is live by the actual indexed fork and pre-existing
parent. The new paired heights are exactly those prescribed in Book.fold. -/
namespace PortRefresh
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortScanArena (Arena Protected mark)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending awakening)
open BoardCalendar (Log History)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive wakeAt)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n R : Nat} {xs : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}
open PortChart.Exit.Sweeper (Within Plays Cue deck order sweep Complete Present Realized doneOnce)
open PortChart.Exit.Sweeper.Driver (price program)
open PortChart.Replay (Untouched)
open PortClip (Owners Tags)
variable {ds es : List Cue} {postS : Store F}
open PortLaunch.Records (ptr Item)
open PortClockShift (code)
open PortScanTariff (packet)
open ParityPrice (Lex)
open PortRecordStart (Sources Payload Banks)
open PortRecordBank (Trees labels)
open PortRole (Words bank bits)
variable {a : Desk F P} {cap : Option (Lex P)} {trees : Trees}
open PortClip (Encounter Offered site)
open ForestLine.Executable (Book Cutout Shelf)
variable {ys : List Nat} {c : Cutout}

theorem Prices.read (h : Prices t u x a) (keep : y.value=x.value) :
    Prices t u y a := by
  intro i hi
  rw [←h _ hi]
  unfold PortDeadlineMerge.key
  rw [keep]

theorem Prices.clip (h : Prices t u x a)
    (fresh : a.shelf.Fresh (a.tag c (2*k) (2*k+1)))
    (gate : a.s.mouth c∈a.shelf.axes)
    (edit : Freshened x y (ptr (queueBase t u) (a.s.mouth c)) (ptr (queueBase t u) (2*k))) :
    Prices t u y (a.clip c (2*k) (2*k+1)) := by
  intro i mi
  change PortDeadlineMerge.key y _=(a.s.fold c (2*k) (2*k+1)).g.h i
  rcases PortRole.entered mi with e|e|old
  · subst i
    rw [edit.tip,h _ gate]
    simp only [Book.fold,ite_true]
  · subst i
    rw [show ptr (queueBase t u) (2*k+1)=ptr (queueBase t u) (2*k)+2 by unfold ptr;omega,
      edit.bud,h _ gate]
    simp only [Book.fold,ite_true,ite_eq_right (show 2*k+1≠2*k by omega)]
  have free : i≠2*k ∧ i≠2*k+1 := Shelf.freed fresh old
  rw [(Book.oldAxis fresh old).1,←h i old]
  unfold PortDeadlineMerge.key
  rw [edit.vals _ (by unfold ptr;omega),edit.vals _ (by unfold ptr;omega)]

theorem offerRun (h : Offered t u R d S v s x r q k ys archive sc A rs E f w i j)
    (parent : ∃ p,(site q f i j k).stem=some p)
    (wide : 128≤header t) (old : Prices t u x f.desk)
    (roles : Words u.n R x (f.fuseAt i j (2*k) (2*k+1)).desk) :
    ∃ y,Runs sc u (installPrices t) x y (97*physical u.n+78) ∧
      Offered t u R d S v s y r q k ys archive sc A rs E f w i j ∧
      Words u.n R y (f.fuseAt i j (2*k) (2*k+1)).desk ∧
      Prices t u y (f.fuseAt i j (2*k) (2*k+1)).desk := by
  have g := h.collision
  have st := g.start.loaded
  have live := g.session.armed.ready.live
  have fork := live.forkRead g.meet g.root
  let c := f.desk.indexedFork i j
  have addr : x.index 25=q.desk.s.mouth c := h.gate
  have high := st.stock.high
  have kh := st.stock.room k List.mem_cons_self
  have free := (st.stock.toReady.fresh c).1
  obtain ⟨p,e⟩ := parent
  change q.desk.s.before c=some p at e
  rw [g.session.desk] at addr high e free
  have fresh : f.desk.shelf.Fresh (f.desk.tag c (2*k) (2*k+1)) := free
  have member : f.desk.s.mouth c∈f.desk.shelf.axes :=
    (live.receives fork.root.1 (live.oldStem rfl fork e).1).1.1
  have ne : f.desk.s.mouth c ≠ 2*k ∧ f.desk.s.mouth c ≠ 2*k+1 :=
    Shelf.freed fresh member
  obtain ⟨y,run,done⟩ := installRun sc st.space st.stored addr (high _ member) kh ne.1 ne.2
  have lo := (PortRole.space h.arena wide).2.2
  have copy : PortRole.Same u.n R x y := fun n l _=>done.keep n (by unfold bank at l;omega)
  have bound : ∀ n∈(f.fuseAt i j (2*k) (2*k+1)).desk.shelf.axes,n<physical u.n := by
    simp only [Frontline.fuseAt,g.dir]
    exact PortRole.clippedBound high kh
  refine ⟨y,run,keepOffer h wide done.keep done.field done.res,roles.copy copy bound,?_⟩
  simp only [Frontline.fuseAt,g.dir]
  exact old.clip fresh member done

#print axioms Prices.read
#print axioms Prices.clip
#print axioms offerRun

end PortRefresh
