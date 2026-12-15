import PortNormalized
import PortPivotPaid
import PortReservation

/-!
Point operations and a whole pivot queue can coexist in one finite body.
The queue copy returns to its cursor; point calls return directly, so an
ordinary sparse lookup never incurs an O(N) cursor traversal. The price
for the two alternatives is identical. The queue case consumes either a
late disjoint reservation or a previously allocated lane, derives its own
certified post-book and uses the literal backward loop and measured lead
and continuation. A zero-length queue is allowed only on the final debit.
-/
namespace PortRoute
open Lean.Grind PortPrefix PortBill PortResidual PortDispatchLedger
open PortDispatchSteps (Transition total split)
open PortPivotSeries (book Legal)
open PortPivotPaid (Output)
open PortPivotTickets (Available Table)
open PortPivotBook (held)
open PortRankLedger (Billed)
open PortController (step join)
open PortStencilNext (addr)
open PortFuel (prices)
open StencilRelink (Buffer)
open StencilPivotQueue (Queue Pairs)
open FiveStore (Store eval)
open FiveBound (width)
open PhaseMachine (Bill)
open RollKernel (Recipe)
open RollCode (Tape pack)
open ParityCode ParityRectRun

variable {k : Nat} {a : Recipe .rect (2*k) (4*k+1)}
  {ret c deg : Nat} {front back : Program}

theorem enough (a : Recipe .rect (2*k) (4*k+1)) :
    PortPivotFee.minimum a.tab ≤ minimum a := by
  unfold PortPivotFee.minimum PortPivotFee.base StencilPivotBuild.factor StencilPivotBuild.price
    minimum PortGraftLedger.minimum PortEditLedger.minimum StencilEdit.factor StencilEdit.overhead
  omega

theorem colocate (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front gap onset : Program)
    (reject done : Nat) (more : Program) :
    ∃ tail, body a ret front (PortRelease.back a ret front gap tail)=
      PortPivotLoop.body a reject done
        (PortChart.commit a.tab (PortRelease.before a ret front gap) onset) more := by
  simp only [PortPivotLoop.body,PortPivotProducer.body,
    PortPivotProducer.front,PortPivotGate.pre,PortPivotGate.screen,PortPivotGate.testAt,
    PortPivotGuard.extend,PortPivotGuard.test,body,PortStencilPortal.wrap,PortChart.commit,
    PortRelease.back,PortRelease.before,PortChart.addr,List.append_assoc]
  exact ⟨_,rfl⟩

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] {v w : Book F P} {n m : Nat} {xs : Pairs}

def Open (m n : Nat) (v : Book F P) (xs : Pairs) : Prop :=
  ∃ h : Table m n v, Available h xs.length

theorem late (h : Table m n v) (old : h.exchange.rows.length=0)
    (labels : PortReservation.Disjoint (PortLedger.names (lines m n) h.record) xs) :
    Open m n v xs := ⟨_,PortReservation.available h old labels⟩

inductive Route (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front back : Program)
    (sc : Scalars P) (u : Input F P) (c deg : Nat) (v w : Book F P) (bill : Bill)
    (start : Ctrl F P) (post : Ctrl F P → Prop) : Prop where
  | single (ok : Certified u.m u.n w) (ext : Extends v w)
      (call : Transition a ret front back sc u c deg v w bill start post)
  | batch {reject done D i : Nat} {p more : Program} {ctrl : Ctrl F P} {x : Tape F}
      {s : Store F} {xs : Pairs}
      (site : body a ret front back=PortPivotLoop.body a reject done p more)
      (lead : Segment (step (body a ret front back) sc u) start (pack ctrl x (addr p)) i)
      (cap : i≤cost bill (prices u.n c deg (kernel a u.n)))
      (b : Buffer a.tab s (physical u.n) (width u.n) D x)
      (q : Queue a.tab (physical u.n) D x xs) (h : held u.n v s)
      (labels : Open u.m u.n v xs)
      (legal : Legal (physical u.n) (eval s) xs)
      (actual : w=book u.n v s xs)
      (finish : ∀ y, Output a.tab u.n D v s xs x y →
        ∃ z j, Segment (step (body a ret front back) sc u) (pack ctrl y done) z j ∧
          j≤cost bill (prices u.n c deg (kernel a u.n)) ∧ post z)

variable [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {bill : Bill} {start : Ctrl F P} {post : Ctrl F P → Prop}

theorem Route.realize (r : Route a ret front back sc u c deg v w bill start post)
    (hn : 0<u.n) (mode : Billed u.n v w bill)
    (work : size v<size w ∨ bill=diff (tab u.n w) (spent u.n v)) :
    Certified u.m u.n w ∧ Extends v w ∧
    ∃ y i, Segment (step (body a ret front back) sc u) start y i ∧
      i≤cost bill (tariff a c deg u.n) ∧ post y := by
  cases r with
  | single ok ext call => exact ⟨ok,ext,call.realize hn ok ext mode⟩
  | @batch reject done D i p more ctrl x s xs site lead cap b q h labels legal actual finish =>
    subst w
    obtain ⟨g,available⟩ := labels
    have ok := PortPivotTickets.series g available h legal
    have live : xs≠[] ∨ bill=diff (tab u.n (book u.n v s xs)) (spent u.n v) := by
      refine work.imp_left ?_
      intro bigger empty
      subst xs
      exact Nat.lt_irrefl _ bigger
    obtain ⟨y,j,e,pay,out⟩ := PortPivotPaid.execute a reject done sc u ctrl p more deg
      hn (enough a) b q h legal mode live
    rw [←site] at e
    obtain ⟨z,l,f,lim,zpost⟩ := finish y out
    refine ⟨ok,out.ordered,z,_,join (join lead e) f,?_,zpost⟩
    rw [tariff,split]
    omega

#print axioms enough
#print axioms colocate
#print axioms late
#print axioms Route.realize
end PortRoute
