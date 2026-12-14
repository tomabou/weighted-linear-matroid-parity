import PortDispatchLedger
import PortBufferStart

/-!
A fixed dispatcher implements the store part of every engine transition.
Control-only host steps must leave the edit and query streams unchanged.
The one non-dispatching query variant is an actual failed zero probe.
The instruction proof for a successful call ends at the *entry* of the
dispatcher, and resumes only after the checked return. It neither replays
the dispatcher nor supplies its cost or its output. The prefix and suffix
budgets add as constants, not as two debits to the transcript.
-/
namespace PortDispatchSteps
open Lean.Grind PortBill PortPrefix PortStoreABI PortDispatchLedger PortFuel
open PortRankLedger (Billed)
open PortBufferLedger (Observed)
open StencilRelink (Buffer)
open PortStencilNext (addr)
open RollCode (Tape pack)
open RollKernel (Recipe)
open FiveStore (Store)
open FiveBound (width)
open PhaseMachine (Bill)
open SinglePortDriver (Driver)
open ParityCode ParityRectRun
open PortController (step join Entry)
open PortDriverLink (ExitShape)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {k : Nat}

def total (a : Recipe .rect (2*k) (4*k+1)) (c : Nat) := c+minimum a+c

inductive Transition (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front back : Program)
    (sc : Scalars P) (u : Input F P) (c deg : Nat) (before after : Book F P) (bill : Bill)
    (start : Ctrl F P) (post : Ctrl F P → Prop) : Prop where
  | host {y : Ctrl F P} {l : Nat}
      (fixed : before.log.edits=after.log.edits)
      (noRead : before.log.queries=after.log.queries)
      (e : Segment (step (body a ret front back) sc u) start y l)
      (cap : l≤cost bill (prices u.n c deg (kernel a u.n))) (done : post y)
  | probe {s : Store F} {i j : Nat} {y : Ctrl F P} {l : Nat}
      (seen : Observed u.n before after s i j)
      (bound1 : i<physical u.n) (bound2 : j<physical u.n) (zero : FiveStore.eval s i j=0)
      (e : Segment (step (body a ret front back) sc u) start y l)
      (cap : l≤cost bill (prices u.n c deg (kernel a u.n))) (done : post y)
  | dispatch {ctrl : Ctrl F P} {x : Tape F} {s : Store F} {D i : Nat}
      (lead : Segment (step (body a ret front back) sc u) start (pack ctrl x (addr front)) i)
      (cap : i≤cost bill (prices u.n c deg (kernel a u.n)))
      (b : Buffer a.tab s (physical u.n) (width u.n) D x)
      (h : Call u.n D s before after x (x.ix 17))
      (finish : ∀ y, Returned a.tab u.n D (x.ix 17) after x y →
        ∃ z j, Segment (step (body a ret front back) sc u) (pack ctrl y ret) z j ∧
          j ≤ cost bill (prices u.n c deg (kernel a u.n)) ∧ post z)

variable {a : Recipe .rect (2*k) (4*k+1)} {ret c deg : Nat} {front back : Program}
  {sc : Scalars P} {u : Input F P} {before after : Book F P} {bill : Bill}
  {start : Ctrl F P} {post : Ctrl F P → Prop}

theorem split (a : Recipe .rect (2*k) (4*k+1)) (n c deg : Nat) (bill : Bill) :
    cost bill (prices n (total a c) deg (kernel a n)) =
      cost bill (prices n c deg (kernel a n))+
      cost bill (prices n (minimum a) deg (kernel a n))+
      cost bill (prices n c deg (kernel a n)) := by
  simp only [PortFuel.scale,PortAdaptive.factor,total,Nat.add_mul]

theorem Transition.direct {ctrl : Ctrl F P} {x : Tape F} {s : Store F} {D i : Nat}
    (lead : Segment (step (body a ret front back) sc u) start (pack ctrl x (addr front)) i)
    (cap : i≤cost bill (prices u.n c deg (kernel a u.n)))
    (b : Buffer a.tab s (physical u.n) (width u.n) D x)
    (h : Call u.n D s before after x (x.ix 17))
    (done : ∀ y, Returned a.tab u.n D (x.ix 17) after x y → post (pack ctrl y ret)) :
    Transition a ret front back sc u c deg before after bill start post :=
  .dispatch lead cap b h (fun y hy => ⟨_,0,.stay _,Nat.zero_le _,done y hy⟩)

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P]

theorem Transition.realize (h : Transition a ret front back sc u c deg before after bill start post)
    (hn : 0<u.n) (ok : Certified u.m u.n after) (grows : Extends before after)
    (mode : Billed u.n before after bill) :
    ∃ y i, Segment (step (body a ret front back) sc u) start y i ∧
      i ≤ cost bill (prices u.n (total a c) deg (kernel a u.n)) ∧ post y := by
  rw [split]
  cases h with
  | host _ _ e cap done | probe _ _ _ _ e cap done =>
    exact ⟨_,_,e,by omega,done⟩
  | @dispatch ctrl x s D i lead cap b h finish =>
    obtain ⟨y,j,e,p,r⟩ := execute a ret sc u ctrl front back hn (Nat.le_refl _) deg h rfl
      ok grows mode b
    obtain ⟨z,l,g,w,t⟩ := finish y r
    exact ⟨z,_,join (join lead e) g,by omega,t⟩

#print axioms split
#print axioms Transition.direct
#print axioms Transition.realize
end PortDispatchSteps
