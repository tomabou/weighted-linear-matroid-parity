import PortBatchArchive

/-!
Attach a measured peeling prefix to the exact backward-loop site. Input
array production and the relabel continuation have separate host slices;
neither replays or postulates the cost of finding the matching, checking
pivot guards, masking ledger rotations, or retaining the queue sentinel.
-/
namespace PortPeelAttach
open Lean.Grind PortPrefix PortBill PortDispatchLedger PortBatchArchive
open PortPivotBook (held)
open PortPivotSeries (book store ambient)
open PortRankLedger (Billed)
open PortChart (Labels queueBase)
open PortPivot (Bid)
open PortRoute (Route)
open PortPeelPlan (Plan)
open PortStencilNext (addr)
open PortFuel (prices)
open PortController (step join)
open StencilPivotQueue (Pairs)
open StencilStartup (directory)
open StencilRelink (Buffer)
open RollCode (Tape pack)
open RollKernel (Recipe)
open TensorBlocks (Table)
open FiveStore (Store eval)
open FiveBound (width)
open PhaseMachine (Bill)
open ParityCode ParityRectRun

variable {k n c h b deg q R : Nat} {bill : Bill}

theorem add (n c h deg R : Nat) (bill : Bill) : cost bill (prices n (c+h) deg R) =
    cost bill (prices n c deg R)+cost bill (prices n h deg R) := by
  simp only [PortFuel.scale,PortAdaptive.factor,Nat.add_mul]

theorem raise (small : h≤c) (n deg R : Nat) (bill : Bill) :
    cost bill (prices n h deg R) ≤ cost bill (prices n c deg R) := by
  rw [PortFuel.scale,PortFuel.scale]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] {v : Book F P} {s : Store F} {xs : Pairs} {rows cols : List Nat}
    {x y z : Tape F} {ctrl start : Ctrl F P} {sc : Scalars P} {u : Input F P}
    {L : Labels} {d : Bid} {a : Recipe .rect (2*k) (4*k+1)}
    {reject ret done i : Nat} {p front back more pre : Program} {post : Ctrl F P→Prop}

structure After (t : Table) (u : Input F P) (d : Bid) (L : Labels) (v : Book F P)
    (s : Store F) (xs : Pairs) (ctrl : Ctrl F P) (done : Nat) (x z : Tape F) : Prop where
  restored : Restored t u d L xs (pack ctrl z done)
  buffer : Buffer t (store u.n s xs) (physical u.n) (width u.n) (directory t u.n) z
  guard : PortPeelABI.Guard t (physical u.n) (directory t u.n) (queueBase t u) x z
  dense : eval (store u.n s xs)=ambient (eval s) xs
  stored : held u.n (book u.n v s xs) (store u.n s xs)
  ordered : Extends v (book u.n v s xs)
  growth : size (book u.n v s xs)=size v+xs.length

def Closing (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (front back : Program)
    (sc : Scalars P) (u : Input F P) (d : Bid) (L : Labels) (v : Book F P)
    (s : Store F) (xs : Pairs) (ctrl : Ctrl F P) (done : Nat) (x : Tape F)
    (c deg : Nat) (bill : Bill) (post : Ctrl F P→Prop) : Prop :=
  ∀ z, After a.tab u d L v s xs ctrl done x z →
    ∃ out l, Segment (step (body a ret front back) sc u) (pack ctrl z done) out l ∧
      l≤cost bill (prices u.n c deg (kernel a u.n)) ∧ post out

variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem attach (hn : 0<u.n) (hc : b+PortPeelSalary.minimum a.tab≤c)
    (pl : Plan u.m u.n v s rows cols xs q)
    (site : body a ret front back=PortPivotLoop.body a reject done p more)
    (lead : Segment (step (body a ret front back) sc u) start (pack ctrl x (addr pre)) i)
    (prefixCost : i≤cost bill (prices u.n b deg (kernel a u.n)))
    (banks : Banks a.tab u d L (pack ctrl x (addr pre))) (old : held u.n v s)
    (mode : Billed u.n v (book u.n v s xs) bill)
    (work : rows≠[] ∨ bill=diff (tab u.n (book u.n v s xs)) (spent u.n v))
    (peel : ∃ y j, Segment (step (PortPivotLoop.body a reject done p more) sc u)
        (pack ctrl x (addr pre)) (pack ctrl y (addr p)) j ∧
      j≤PortPeelSalary.fee a.tab (physical u.n) (width u.n) rows.length ∧
      PortPeelABI.Output a.tab s (physical u.n) (width u.n)
        (directory a.tab u.n) (queueBase a.tab u) xs x y)
    (finish : Closing a ret front back sc u d L v s xs ctrl done x c deg bill post) :
    Route a ret front back sc u c deg v (book u.n v s xs) bill start post := by
  obtain ⟨y,j,run,lim,out⟩ := peel
  rw [←site] at run
  refine .batch site (join lead run) ?_ out.buffer out.queue old pl.openLane pl.legal rfl ?_
  · have due := pl.salary a deg hn (Nat.le_refl _) mode work
    have paid := raise hc u.n deg (kernel a u.n) bill
    rw [add] at paid
    rw [Nat.add_comm j i]
    exact Nat.le_trans (Nat.add_le_add prefixCost (Nat.le_trans lim due)) paid
  intro z r
  have room : 5*xs.length+1≤2*physical u.n := by rw [pl.length]; exact pl.slots
  exact finish z ⟨restored banks out r room,r.buffer,out.guard.trans r.stable,
    r.dense,r.stored,r.ordered,r.progress⟩

#print axioms add
#print axioms raise
#print axioms attach
end PortPeelAttach
