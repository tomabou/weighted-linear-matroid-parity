import PortChartGaugeArchived
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Replay the actual physical peel and exact chronological pivot log without requiring a fresh ticket table. -/
namespace PortEpochPeel
open Lean.Grind PortLedger PortPrefix PortBill PortTrace
open PortPivotSeries (book Legal)
open PortPivotTickets (Table Available)
open PortRoute (Open)
open PortRankLedger (Billed)
open StencilPivotQueue (Pairs)
open FiveStore (Store Mat eval)
open FiveBound (width)
open PhaseMachine (Bill)
open RollKernel (Recipe)

variable {g L m n k : Nat} {d : Record}

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] {v : Book F P} {s : Store F}
  {xs : Pairs} {R C : List Nat} {f : Nat → Nat}

structure Plan (m n : Nat) (v : Book F P) (s : Store F) (R C : List Nat)
    (xs : Pairs) (probes : Nat) : Prop where
  answer : PortForcedMatch.solve (eval s) R C=some (xs,probes)
  probesBound : probes≤3*R.length^2
  rows : (xs.map Prod.fst).Perm R
  cols : (xs.map Prod.snd).Perm C
  slots : 5*R.length+1≤2*physical n
  length : xs.length=R.length
  limit : xs.length≤physical n
  equal : C.length=R.length
  legal : Legal (physical n) (eval s) xs


omit [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] in
theorem prepare (slots : 5*R.length+1≤2*physical n)
    (live : UniqueIn (R++C) (List.range (physical n)))
    (unique : ParityNonzero.Only (eval s) R C f) :
    ∃ xs probes, Plan m n v s R C xs probes := by
  obtain ⟨xs,p,answer,perm,time,legal⟩ :=
    PortPivotPeel.exact live.1 unique
      (fun _ hi => List.mem_range.mp (live.2 hi))
  have rc := (PortForcedMatch.begin live.1 unique).paired
  have len : xs.length=R.length := by simpa using perm.length_eq
  have rows : (xs.map Prod.fst).Perm R := by simpa [Function.comp_def] using perm.map Prod.fst
  have cols : (xs.map Prod.snd).Perm C := by
    apply List.Perm.trans _ rc.symm
    simpa [Function.comp_def] using perm.map Prod.snd
  exact ⟨xs,p,answer,time,rows,cols,slots,len,by omega,
    by simpa using rc.length_eq,legal⟩

variable [Std.IsLinearOrder P] [OrderedAdd P] {q c : Nat} {bill : Bill}

omit [DecidableEq P] in
theorem Plan.salary (p : Plan m n v s R C xs q)
    (a : Recipe .rect (2*k) (4*k+1)) (deg : Nat) (hn : 0<n)
    (hc : PortPeelSalary.minimum a.tab≤c)
    (mode : Billed n v (book n v s xs) bill)
    (work : R≠[] ∨ bill=diff (tab n (book n v s xs)) (spent n v)) :
    PortPeelSalary.fee a.tab (physical n) (width n) R.length ≤
      cost bill (PortFuel.prices n c deg (PortDispatchLedger.kernel a n)) := by
  rw [←p.length]
  apply PortPeelSalary.paid a deg hn hc p.limit p.legal mode
  exact work.imp_left (fun h => List.length_pos_iff.mp (by rw [p.length];exact List.length_pos_iff.mpr h))

end PortEpochPeel

namespace PortEpochRun
open PortPeelAttach
open Lean.Grind PortPrefix PortBill PortDispatchLedger PortBatchArchive
open PortPivotBook (held)
open PortPivotSeries (book store ambient)
open PortRankLedger (Billed)
open PortChart (Labels queueBase)
open PortPivot (Bid)
open PortRoute (Route)
open PortEpochPeel (Plan)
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

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] {v : Book F P} {s : Store F} {xs : Pairs} {rows cols : List Nat}
    {x y z : Tape F} {ctrl start : Ctrl F P} {sc : Scalars P} {u : Input F P}
    {L : Labels} {d : Bid} {a : Recipe .rect (2*k) (4*k+1)}
    {reject ret done i : Nat} {p front back more pre : Program} {post : Ctrl F P→Prop}

variable [Std.IsLinearOrder P] [OrderedAdd P]

omit [DecidableEq P] in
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
    ∃ y l, Segment (step (body a ret front back) sc u) start y l ∧
      l ≤ cost bill (PortResidual.tariff a c deg u.n) ∧ post y := by
  obtain ⟨y,j,run,lim,out⟩ := peel
  rw [←site] at run
  have prep : j+i≤cost bill (prices u.n c deg (kernel a u.n)) := by
    have due := pl.salary a deg hn (Nat.le_refl _) mode work
    have paid := raise hc u.n deg (kernel a u.n) bill
    rw [add] at paid
    rw [Nat.add_comm j i]
    exact Nat.le_trans (Nat.add_le_add prefixCost (Nat.le_trans lim due)) paid
  have live : xs≠[] ∨ bill=diff (tab u.n (book u.n v s xs)) (spent u.n v) :=
    work.imp_left (fun h => List.length_pos_iff.mp (by rw [pl.length];exact List.length_pos_iff.mpr h))
  obtain ⟨z,m,e,pay,r⟩ := PortPivotPaid.execute a reject done sc u ctrl p more deg
      hn (PortRoute.enough a) out.buffer out.queue old pl.legal mode live
  rw [←site] at e
  have room : 5*xs.length+1≤2*physical u.n := by rw [pl.length]; exact pl.slots
  obtain ⟨w,l,f,lim',done'⟩ := finish z ⟨restored banks out r room,r.buffer,out.guard.trans r.stable,
    r.dense,r.stored,r.ordered,r.progress⟩
  refine ⟨w,_,join (join (join lead run) e) f,?_,done'⟩
  rw [PortResidual.tariff,PortDispatchSteps.split]
  omega

#print axioms attach
end PortEpochRun

