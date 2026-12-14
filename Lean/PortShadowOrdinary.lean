import PortShadowBare
import PortRefreshOrigin
import PortShadowStatic

/-! Rebase and duplicate an arbitrary ordinary Atlas panel. The original
slot numbers, ancestor flag, strips and two raw witnesses are outside
the low working registers of this bridge. -/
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
open PortAtlas (Cycle Actual Panel)
open PortScanRecovered (roster)
variable {D : Job F P} {orig : Ctrl F P} {c : Cycle F P} {rec : Record}

def ordinary (t : Table) := PortRefresh.carry t ;;ₚ birth t

structure Bridge (t : Table) (D : Job F P) (R : Nat) (x y : Ctrl F P) : Prop where
  index : ∀i,i<10∨96<i→y.index i=x.index i
  val : ∀i,i<queueBase t D.u∨queueBase t D.u+D.N≤i→
    i<base D.u.n R∨base D.u.n R+2*D.N≤i→y.value i=x.value i
  field : ∀i,3≤i→y.field i=x.field i
  result : y.result=x.result

theorem Bridge.pair (b : Bridge t D R x y) : PortClockShift.pair y=PortClockShift.pair x := by
  unfold PortClockShift.pair
  rw [b.index _ (by decide),b.index _ (by decide)]

theorem Bridge.static (b : Bridge t D R x y) (lo : 128≤R) : Static D.u.n R x y :=
  fun i l _=>b.index i (by omega)

theorem Bridge.old (b : Bridge t D R x y) (p : Arena t D.u R x) (h : PortChart.Signed D x) :
    PortChart.Signed D y := by
  have lo : 16+3*D.N≤queueBase t D.u := by unfold Job.N queueBase flags archive;omega
  have := p.above
  have := PortFreshBank.before t D.u
  have := PortScanArena.order t D.u
  intro i mi
  rw [b.val _ (by unfold Job.bank;omega) (by unfold Job.bank base;omega),
    b.val _ (by unfold Job.bank;omega) (by unfold Job.bank base;omega)]
  exact h i mi

theorem ordinaryRun (h : Panel t D orig c rec x) (wide : 128≤header t) :
    ∃y,Runs D.sc D.u (ordinary t) x y (573*D.N+137) ∧ Bridge t D (orig.index 2) x y ∧
      Actual t D orig c rec y ∧ Plan t D.u (orig.index 2) y (roster D) c.desk ∧
      Signed D.u.n (orig.index 2) y c.desk c.purse ∧
      c.desk.shelf.D=[] ∧ c.desk.shelf.E=[] := by
  obtain ⟨v,j,g,p,w⟩ := PortRefresh.rebase h.plan wide
  have a : Actual t D orig c rec v := PortRefresh.keepPrices h.actual wide
    (fun i l=>g.fix i (by omega)) g.field g.res
  obtain ⟨_,nil₁,nil₂,aligned⟩ := barePrices h.actual.phase.base h.bare
  obtain ⟨y,k,f,b,plan,signed⟩ := start a w p wide aligned
  refine ⟨y,(j.seq k).mono (by unfold physical Job.N;omega),⟨?_,?_,?_,
    f.res.trans g.res⟩,b,plan,signed,nil₁,nil₂⟩
  · intro i e;exact (f.ix i (by omega)).trans (g.fix i (by omega))
  · intro i l r;exact (f.val i r).trans (g.vals i l)
  intro i _
  rw [f.field,g.field]

#print axioms Bridge.pair
#print axioms Bridge.static
#print axioms Bridge.old
#print axioms ordinaryRun

end PortShadow
