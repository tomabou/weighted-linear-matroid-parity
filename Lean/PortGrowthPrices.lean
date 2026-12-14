import PortGrowthOffer

/-! A frame for live cap and historical archive words above the price operands. -/
namespace PortShadow
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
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
open PortRefresh (Plan Prices)
open PortDeadlineMerge (key)
variable {δ : Lex P}
open PortClip (Encounter Offered site)
open ForestLine.Executable (Book Cutout Shelf)
open PortRefresh (Freshened keepOffer)
variable {ys : List Nat} {c : Cutout}

theorem offerSteady (h : Offered t u R d S v s x r q k ys archive sc A rs E f w i j)
    (parent : ∃ p,(site q f i j k).stem=some p)
    (wide : 128≤header t) (old : Prices t u x f.desk)
    (roles : Words u.n R x (f.fuseAt i j (2*k) (2*k+1)).desk)
    (signed : Signed u.n R x f.desk w) :
    ∃ y,Runs sc u (installBoth t) x y (599*physical u.n+195) ∧
      Offered t u R d S v s y r q k ys archive sc A rs E f w i j ∧
      Words u.n R y (f.fuseAt i j (2*k) (2*k+1)).desk ∧
      Prices t u y (f.fuseAt i j (2*k) (2*k+1)).desk ∧
      Signed u.n R y (f.fuseAt i j (2*k) (2*k+1)).desk (w.fuse f i j (2*k) (2*k+1)) ∧
      Static u.n R x y ∧ PortGrowth.Steady x y u.n R := by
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
  obtain ⟨z,first,born⟩ := plantRun sc st.space h.arena st.stored
    g.start.resident.buffer.live.factors.dim addr (high _ member) kh wide
  have frame := keepOffer h wide born.keep born.field born.res
  have loaded := frame.collision.start.loaded
  obtain ⟨y,second,done⟩ := PortRefresh.installRun sc loaded.space loaded.stored
    ((born.keep 25 (by decide)).trans addr) (high _ member) kh ne.1 ne.2
  have lo := PortRole.space h.arena wide
  have ord := PortScanArena.order t u
  have copy : ∀i,i<10 ∨ 23<i → y.index i=x.index i :=
    fun i e=>(done.keep i e).trans (born.keep i e)
  have bound : ∀ n∈(f.fuseAt i j (2*k) (2*k+1)).desk.shelf.axes,n<physical u.n := by
    simp only [Frontline.fuseAt,g.dir]
    exact PortRole.clippedBound high kh
  have price : Prices t u z f.desk := by
    intro l lm
    have := high l lm
    rw [←old l lm]
    unfold key
    rw [born.vals _ (by unfold ptr base;omega),born.vals _ (by unfold ptr base;omega)]
  refine ⟨y,(first.seq second).mono (by omega),keepOffer frame wide done.keep done.field done.res,
    roles.copy (fun n l _=>copy n (by unfold bank at l;omega)) bound,?_,?_,
    fun i l _=>copy i (by omega),⟨fun i l _=>copy i (by omega),?_⟩⟩
  · simp only [Frontline.fuseAt,g.dir]
    exact price.clip fresh member done
  apply SignedAt.transport (x:=z) _ bound
  · intro l le _
    exact done.vals l (by unfold ptr;omega)
  simp only [Frontline.fuseAt,Books.fuse,g.dir,Books.respond]
  exact signed.clip old fresh member born

  intro i l
  exact (done.vals i (by unfold ptr;omega)).trans (born.vals i (by unfold ptr base;omega))
#print axioms offerSteady

end PortShadow
