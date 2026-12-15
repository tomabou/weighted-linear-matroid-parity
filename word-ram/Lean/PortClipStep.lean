import PortClipLeg
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Source and normal contractions use the same fixed physical program.
A normal contraction returns the changed store, the rank receipt, its
actual rebuild count, an armed next session and a fully prepared chart.
The raw parent, gate and inside labels are host data, never a matrix
or a proof object. The mask is unnecessary for a source contraction. -/
namespace PortClip
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortRoster.Stem (encode mark)
open PortRosterFuse (Staged clip)
open PortClipVacant (Pair Zero)
open ForestLine (Touch)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (demand)
open PortFreshBank (Loaded Session Meter)
open PortRawPath (Resident)
open PortWalkPath (Prepared)
open PortLedger (Record)
open TensorBlocks (Table)
open ForestLine.Executable (Frontline Desk Shelf Clip Cutout)
open BoardCalendar (Log History)
open FiveStore (Store eval)
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n : Nat} {R C xs ys : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ z₁ : Record} {q b : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f g : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels}

open PortScanArena (Guard)
open RollKernel (Recipe)
open FiveBound (width)
open PortRankLedger (Added)
variable {l p : Nat}

structure Collision (t : Table) (u : Input F P) (d : Bid) (S : Labels)
    (v : PortPrefix.Book F P) (s : Store F) (x : Ctrl F P) (r : Roster)
    (q : Log F P) (k : Nat) (ys : List Nat) (z₀ z₁ : Record)
    (sc : Scalars P) (A : L→Nat→F) (rs : List L) (E : List Nat)
    (f : Frontline F P) (i j : Nat) : Prop where
  start : Prepared t u d S v s x r q (k::ys) z₀
  session : Session t u z₀ sc A rs E q f x (k::ys)
  meet : f.desk.meet=some (i,j)
  root : f.desk.ancestorAt i=f.desk.ancestorAt j
  dir : f.desk.route f.mark (f.desk.indexedFork i j)=.fuse
  valid : PortLedger.Valid (lines u.m u.n) z₁
  actual : demand z₁=demand z₀+1
  same : z₁.start=z₀.start
  pointer : x.index 24=encode (clip q (f.desk.indexedFork i j) k).stem
  zero : Zero (eval s) (k::ys)

abbrev site (q : Log F P) (f : Frontline F P) (i j k : Nat) :=
  clip q (f.desk.indexedFork i j) k
abbrev step (q : Log F P) (f : Frontline F P) (i j k : Nat) :=
  q.fold (f.desk.indexedFork i j) (2*k) (2*k+1)
abbrev painted (q : Log F P) (f : Frontline F P) (i j k : Nat) (r : Roster) :=
  mark r q.desk.shelf (site q f i j k)
def action (s : Store F) (q : Log F P) (f : Frontline F P) (i j k p : Nat) :=
  edit (eval s) (site q f i j k) (key q.desk.shelf (site q f i j k) p)

structure After (t : Table) (u : Input F P) (d : Bid) (S : Labels)
    (v : PortPrefix.Book F P) (s : Store F) (x y : Ctrl F P) (r : Roster)
    (q : Log F P) (k : Nat) (ys : List Nat) (z₁ : Record)
    (sc : Scalars P) (A : L→Nat→F) (rs : List L) (E : List Nat)
    (f : Frontline F P) (i j : Nat) : Prop where
  prepared : Prepared t u d S v s y (painted q f i j k r) (step q f i j k) ys z₁
  session : Session t u z₁ sc A rs E (step q f i j k) (f.fuseAt i j (2*k) (2*k+1)) y ys
  path : History sc q (step q f i j k)
  progress : (f.fuseAt i j (2*k) (2*k+1)).desk.stock<f.desk.stock
  zero : Zero (eval s) ys
  guard : Guard t u x y
  value : y.value=x.value
  result : y.result=x.result

def normalFee (a : Recipe .rect (2*l) (4*l+1)) (n b : Nat) :=
  PortRosterFuse.fee (physical n)+3+cost a n b
def sourceFee (n : Nat) := PortRosterFuse.fee (physical n)+2

variable (a : Recipe .rect (2*l) (4*l+1))
    (h : Collision a.tab u d S v s x r q k ys z₀ z₁ sc A rs E f i j)
include h

theorem source (empty : (site q f i j k).stem=none) :
    ∃ y, Runs sc u (program a) x y (sourceFee u.n) ∧
      After a.tab u d S v s x y r q k ys z₁ sc A rs E f i j := by
  obtain ⟨y,e,leg,hist,progress,pos⟩ :=
    enter h.start h.session h.meet h.root h.dir h.valid h.actual h.same h.pointer
  have ptr : y.index 24=encode (site q f i j k).stem := leg.parent.trans h.pointer
  have test : PortChart.test y (.le 24 11) := by rw [PortChart.test,ptr,empty,leg.clear];decide
  exact ⟨y,(e.seq (Runs.yes test (Runs.skip sc u y) (cmd a))).mono (by unfold sourceFee;omega),
    PortRosterFuse.source h.start pos empty,pos.session,hist,progress,h.zero.pop,
    leg.guard,leg.val,leg.result⟩

theorem normal (stem : (site q f i j k).stem=some p)
    (gate : x.index 25=(site q f i j k).gate)
    (bits : mask a.tab u (site q f i j k).inside x) :
    let op := action s q f i j k p
    ∃ y s₂ b, Runs sc u (program a) x y (normalFee a u.n b) ∧
      FiveStoreBudget.tick (width u.n) s op=some (s₂,b) ∧
      Added u.n v (append v op b) s op ∧
      After a.tab u d S (append v op b) s₂ x y r q k ys z₁ sc A rs E f i j := by
  intro op
  obtain ⟨m,e,leg,hist,progress,pos⟩ :=
    enter h.start h.session h.meet h.root h.dir h.valid h.actual h.same h.pointer
  have ptr : m.index 24=encode (site q f i j k).stem := leg.parent.trans h.pointer
  rw [stem,encode] at ptr
  have test : ¬PortChart.test m (.le 24 11) := by rw [PortChart.test,ptr,leg.clear];omega
  have fresh := (h.start.loaded.stock.toReady.fresh (f.desk.indexedFork i j)).1
  have sparse : q.desk.shelf.Sparse := by rw [h.session.desk];exact h.session.armed.ready.live.sparse
  have contact' := side sparse (contact h.session h.meet h.root stem)
  have feed : Feed a.tab u (site q f i j k) p m :=
    ⟨leg.tip,leg.bud,ptr,leg.gate.trans gate,
      fun i hi=>(leg.bits i hi).trans (bits i hi),Nat.lt_trans (Nat.lt_succ_self _) leg.high,leg.high⟩
  obtain ⟨y,s₂,b,g,exec,out⟩ :=
    run a sc pos.resident.layout pos.resident.buffer feed pos.resident.data
      stem fresh.2.2 (contact'.position h.start)
  have act : FiveStoreBudget.tick (width u.n) s op=some (s₂,b) := exec
  have active := patched pos out act
  obtain ⟨matrix,vac⟩ := restore h.start.matrix h.zero h.start.loaded.stock.once
    (c:=site q f i j k) rfl rfl stem contact' act
  exact ⟨y,s₂,b,(e.seq (Runs.no test g skip)).mono (by unfold normalFee;omega),act,
    (receipt h.start.resident.old act).1,active.restore matrix,active.session,hist,
    progress,vac,leg.guard.trans (Guard.relinked out.frame),
    out.value.trans leg.val,out.result.trans leg.result⟩

#print axioms source
#print axioms normal
end PortClip
