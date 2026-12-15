import PortPivotFee
import PortPivotPeel
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A verified list-pivot engine. It can be entered for the entire ordered
solution of the unique matching problem, without any extra single-pivot
success hypotheses. Loading the queue (and finding the support) is NOT
part of this theorem. The same ledger is used throughout the list,
including width rotations and the terminal cursor test.
-/
namespace PortPivotPaid
open Lean.Grind PortPrefix PortBill PortPivotSeries PortPivotLoop
open PortPivotBook (held)
open PortPivotFee (minimum)
open PortRankLedger (Billed)
open StencilPivotCursor (Stable)
open StencilPivotQueue (Pairs Queue)
open StencilRelink (Buffer)
open FiveStore (Store eval)
open FiveBound (width)
open PhaseMachine (Bill)
open RollKernel (Recipe)
open RollCode (Tape pack)
open TensorBlocks (Table)
open PortStencilNext (addr)
open ParityCode ParityRectRun

variable {F P : Type} [Field F] [DecidableEq F] {s : Store F} {v : Book F P}
  {x : Tape F} {n k D c : Nat} {xs : Pairs} {bill : Bill}

structure Output (t : Table) (n D : Nat) (v : Book F P) (s : Store F) (xs : Pairs)
    (x y : Tape F) : Prop where
  buffer : Buffer t (store n s xs) (physical n) (width n) D y
  empty : Queue t (physical n) D y []
  stable : Stable t (physical n) D x y
  dense : eval (store n s xs)=ambient (eval s) xs
  stored : held n (book n v s xs) (store n s xs)
  ordered : Extends v (book n v s xs)
  progress : PortPrefix.size (book n v s xs)=PortPrefix.size v+xs.length
  rotations : turns n s xs*width n+FiveStore.width (store n s xs)≤FiveStore.width s+xs.length

variable [IntModule P] [LE P] [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P]
  (a : Recipe .rect (2*k) (4*k+1)) (reject done : Nat)
  (sc : Scalars P) (u : Input F P) (ctrl : Ctrl F P) (p back : Program) (deg : Nat)

theorem execute (hn : 0<u.n) (hc : minimum a.tab≤c)
    (b : Buffer a.tab s (physical u.n) (width u.n) D x)
    (q : Queue a.tab (physical u.n) D x xs) (h : held u.n v s)
    (legal : Legal (physical u.n) (eval s) xs)
    (mode : Billed u.n v (book u.n v s xs) bill)
    (work : xs≠[] ∨ bill=diff (tab u.n (book u.n v s xs)) (spent u.n v)) :
    ∃ y j, Segment (PortController.step (body a reject done p back) sc u)
      (pack ctrl x (addr p)) (pack ctrl y done) j ∧
      j ≤ cost bill (PortFuel.prices u.n c deg (PortDispatchLedger.kernel a u.n)) ∧
      Output a.tab u.n D v s xs x y := by
  obtain ⟨y,j,e,l,m,r,f,t⟩ := PortPivotLoop.run a reject done sc u ctrl p back b q legal
  obtain ⟨ext,size⟩ := extension u.n v legal
  exact ⟨y,j,e,Nat.le_trans l (PortPivotFee.pay a hn hc deg legal mode work),
    m,r,f,t,same h xs,ext,size,budget _ _ _⟩

theorem final (hn : 0<u.n) (hc : minimum a.tab≤c)
    (b : Buffer a.tab s (physical u.n) (width u.n) D x)
    (q : Queue a.tab (physical u.n) D x xs) (h : held u.n v s)
    (legal : Legal (physical u.n) (eval s) xs) :
    ∃ y j, Segment (PortController.step (body a reject done p back) sc u)
      (pack ctrl x (addr p)) (pack ctrl y done) j ∧
      j ≤ cost (diff (tab u.n (book u.n v s xs)) (spent u.n v))
        (PortFuel.prices u.n c deg (PortDispatchLedger.kernel a u.n)) ∧
      Output a.tab u.n D v s xs x y :=
  execute a reject done sc u ctrl p back deg hn hc b q h legal (.inr rfl) (.inr rfl)

theorem next (hn : 0<u.n) (hc : minimum a.tab≤c)
    (b : Buffer a.tab s (physical u.n) (width u.n) D x)
    (q : Queue a.tab (physical u.n) D x xs) (h : held u.n v s)
    (legal : Legal (physical u.n) (eval s) xs) (nonempty : xs≠[]) :
    ∃ y j, Segment (PortController.step (body a reject done p back) sc u)
      (pack ctrl x (addr p)) (pack ctrl y done) j ∧
      j ≤ cost (diff (spent u.n (book u.n v s xs)) (spent u.n v))
        (PortFuel.prices u.n c deg (PortDispatchLedger.kernel a u.n)) ∧
      Output a.tab u.n D v s xs x y :=
  execute a reject done sc u ctrl p back deg hn hc b q h legal (.inl rfl) (.inl nonempty)

theorem ordered {R C : List Nat} {m : Nat → Nat} (hn : 0<u.n) (hc : minimum a.tab≤c)
    (b : Buffer a.tab s (physical u.n) (width u.n) D x) (h : held u.n v s)
    (nd : (R++C).Nodup) (w : ParityNonzero.Only (eval s) R C m)
    (bounded : ∀ i, i∈R++C → i<physical u.n) :
    ∃ pairs probes, PortForcedMatch.solve (eval s) R C=some (pairs,probes) ∧
      pairs.Perm (R.map (fun i => (i,m i))) ∧ probes≤3*R.length^2 ∧
      (Queue a.tab (physical u.n) D x pairs →
        ∃ y j, Segment (PortController.step (body a reject done p back) sc u)
          (pack ctrl x (addr p)) (pack ctrl y done) j ∧
          j ≤ cost (diff (tab u.n (book u.n v s pairs)) (spent u.n v))
            (PortFuel.prices u.n c deg (PortDispatchLedger.kernel a u.n)) ∧
          Output a.tab u.n D v s pairs x y) := by
  obtain ⟨pairs,probes,found,perm,limit,legal⟩ := PortPivotPeel.exact nd w bounded
  exact ⟨pairs,probes,found,perm,limit,fun q => final a reject done sc u ctrl p back deg hn hc b q h legal⟩

#print axioms execute
#print axioms final
#print axioms next
#print axioms ordered
end PortPivotPaid
