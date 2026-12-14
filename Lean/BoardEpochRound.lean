import BoardEpochPaid
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word sweep
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


open PortRefresh (Filled)
open PortDeadlineMerge (key)
open PortRole (bank)
open PortZero (post)
variable {i j : Nat}

open PortOrder (contact Branch)
open PortClockShift (pair Stable)
open PortChart.Replay (jumped hop hopRun)
open PortClip (capture)

open BoardCalendar (Sample)
open PortLedger (UniqueIn)
open ParityPrice (Lex)
open PortRefresh (task period)
variable {δ : Lex P}

open PortAtlas (Cycle Page Tail amount weight extendMore appendStep)
open PortCue (Invoiced SettledLedger ActiveClaims)
open PortBill (lines)
open PortPulse (wakeAt)
open PortClockShift (pair)
open PortPrefix (spent diff Certified Extends size)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortOuterDebit (put)
open FiveScanOuter (Chain Step Snapshot)
variable {c b : Cycle F P} {prev cur later : PortPrefix.Book F P}

open PortOrder (Quiet Word commands commandsRun endAt)
open PortFreshBank (Space Stored)
open PortRefresh (initial)
open PortShadow (Signed Static)
open PortClip (Encounter)
open PortChart.Replay (Untouched)
variable {k : Nat} {ys : List Nat}
open PeelArray (Block)
variable {n p l b₀ e : Nat}
open ForestLine.Executable (Shelf Clip)
open PortChart.Exit.Sweeper (scan probe sweep order)
open PortRoster (edit)
open PortRoster.Stem (active)
open PortRoster.Roles (Notice leftClass rightClass)
open PortClip (painted site)
variable {next old : Desk F P}
open PortCue (SweepReturn)
open PortPulse (renameAt)
open PortScanRecovered (roster labels)
open RollKernel (Recipe)
variable {K : Nat}
open PortClip (roots rootsFee Tested)
open PortCue (sweptBook)
open PortPulseRetire (retired)
open PortClip (released)
variable {o : FiveStore.Op F} {out : Store F} {γ ι : Nat}
open PortBill (cost)
open PortResidual (tariff)
open PortController (step join)
open PortTracked (body front back)
open PortNativePC (beginAt codeSite)
open PortScanBoot (middle)
open PortDispatchLedger (kernel)
open PortDispatchSteps (total)
variable {fuel deg reject ret cross : Nat} {left right gap tail : Program}
open PortSplitPC (chunk)
open PortCue (signedSite)
variable {a₀ : Recipe .rect (2*K) (4*K+1)}
open FiveStoreBudget (adds forced force credit)
open PortPulseRetire (edge ops)
open PortLedger (created absorbed expanded Outside)
open PortTrace (Schedule Annotation Ticket rankSlot stageSlot)
open PortChart.Exit.Sweeper.Evict (arity)
open FiveRoundsWork (Batch)
open PortPulse (book waiting pause discover)

theorem Node.roundCharts (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (left : Program) (cross : Nat) (right : Program) (reject ret : Nat) (gap tail : Program)
    (h : Node a.tab D R d S s x r A rs E c i j) (charts:PortEpoch.Complete D c) (wide : 128≤header a.tab)
    (pc : x.pc=inlet a price left) (same : c.desk.ancestorAt i=c.desk.ancestorAt j)
    (good : Good c.ledger (c.now D)) (margin : minimum a≤fuel) (deg : Nat) :
    ∃ y, ∃ b : Cycle F P, ∃ out r' i' j' n, Segment (step (here a price left cross right reject ret gap tail) D.sc D.u) x y n ∧
      n≤debit a D fuel deg c.ledger b.ledger ∧ y.pc=land b.line i' j' (inlet a price left) cross ∧
      Node a.tab D R d S out y r' A rs E b i' j' ∧ Good b.ledger (b.now D) ∧
      Extends c.ledger b.ledger ∧ size c.ledger<size b.ledger ∧ PortEpoch.Complete D b := by
  obtain ⟨p,n₀,e,r₀,where₀,before,held⟩ := enterPC a price left cross right reject ret gap tail h wide pc
  let prior := before.ready.state
  let plan := prior.shape.panel
  obtain ⟨bill⟩ := before.ready.invoice
  have cap : PortCue.minimum a≤fuel := Nat.le_trans (Nat.le_max_left _ _) margin
  obtain ⟨k,ys,o,pre,ι,mid,γ,out,stock,one,_,_,more,press₁⟩ :=
    PortCue.fuseCreditedPC a price reject ret (third a price left) (heading a price left)
      (thirdCode a price left cross ++ right) gap tail (before.meeting same)
      bill before.ready.owns wide plan.words plan.prices prior.signed where₀ cap deg
  rw [secondEq] at press₁
  let fresh := bookAt D.u c i j k o ι γ
  obtain ⟨cert,extended,p₂,n₁,run₁,r₁,where₁,prices,values,frame,next⟩ :=
    press₁.realize D.positive (.inl rfl) (.inl more)
  change Segment (step (here a price left cross right reject ret gap tail) D.sc D.u) p p₂ n₁ at run₁
  change n₁≤debit a D fuel deg c.ledger fresh at r₁
  have afterBill := before.bill same good one ι γ k
  obtain ⟨p₃,b,l,m,instr,reach,clean,nextCharts⟩ :=
    before.afterCharts (v:=fresh) (ys:=ys) (k:=k) charts stock wide same (held _ _ stock) prices values frame next rfl afterBill
  obtain ⟨z,n₂,run₂,r₂,dest,node⟩ := leavePC a price left cross right reject ret gap tail instr reach wide where₁
  have sum := debitAdd a D fuel deg h.valid cert reach.cert extended reach.grows
  have aux := Reach.pay a reach margin deg
  refine ⟨z,b,out,marked c i j k r,l,m,_,join (join e run₁) run₂,?_,dest,node,clean,
    extendMore extended reach.grows,Nat.lt_trans more reach.size,nextCharts⟩
  change debit a D fuel deg c.ledger fresh + debit a D fuel deg fresh b.ledger ≤ _ at sum
  omega

#print axioms Node.roundCharts

open PortBill (ceiling)
section
variable (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (left : Program) (cross : Nat) (right : Program) (reject ret : Nat) (gap tail : Program)
    (h : Node a.tab D R d S s x r A rs E c i j) (charts:PortEpoch.Complete D c) (wide : 128≤header a.tab)
    (pc : x.pc=land c.line i j (inlet a price left) cross)
    (good : Good c.ledger (c.now D)) (margin : minimum a≤fuel) (deg : Nat)

include h charts wide pc good margin in
theorem Node.finishCharts (room : (diff (ceiling D.u.n) (spent D.u.n c.ledger)).scan<k) :
    ∃ y, ∃ b : Cycle F P, ∃ out r' i' j' n, Segment (step (here a price left cross right reject ret gap tail) D.sc D.u) x y n ∧
      n≤debit a D fuel deg c.ledger b.ledger ∧ y.pc=cross ∧
      Cross a.tab D R d S out y r' A rs E b i' j' ∧ Extends c.ledger b.ledger ∧ PortEpoch.Complete D b := by
  induction k generalizing s x r c i j with
  | zero => omega
  | succ k ih =>
    by_cases same : c.desk.ancestorAt i=c.desk.ancestorAt j
    · have start : x.pc=inlet a price left := pc.trans (ite_eq_left same)
      obtain ⟨y,b,out,r',i',j',n₁,run₁,pay₁,pc',node,clean,grow,strict,carried⟩ :=
        Node.roundCharts a price left cross right reject ret gap tail h charts wide start same good margin deg
      have more : (diff (ceiling D.u.n) (spent D.u.n b.ledger)).scan<k := by
        have full := (PortPrefix.spent_bound D.legal.1 D.legal.2.1 node.valid).1
        have stepUp := (PortPrefix.progress D.positive h.valid node.valid grow).2 strict
        simp only [diff] at room ⊢
        omega
      obtain ⟨z,l,o,r₁,i₀,j₀,n₂,run₂,pay₂,done,last,extended,doneCharts⟩ := ih node carried pc' clean more
      have bill := debitAdd a D fuel deg h.valid node.valid last.toNode.valid grow extended
      exact ⟨z,l,o,r₁,i₀,j₀,_,join run₁ run₂,
        Nat.le_trans (by rw [Nat.add_comm];exact Nat.add_le_add pay₁ pay₂) bill,done,last,
        extendMore grow extended,doneCharts⟩
    exact ⟨x,c,s,r,i,j,0,.stay _,Nat.zero_le _,pc.trans (ite_eq_right same),⟨h,same,good⟩,
      ⟨rfl,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _⟩,charts⟩

include h charts wide pc good margin in
theorem Node.runCharts :
    ∃ y, ∃ b : Cycle F P, ∃ out r' i' j' n, Segment (step (here a price left cross right reject ret gap tail) D.sc D.u) x y n ∧
      n≤debit a D fuel deg c.ledger b.ledger ∧ y.pc=cross ∧
      Cross a.tab D R d S out y r' A rs E b i' j' ∧ Extends c.ledger b.ledger ∧ PortEpoch.Complete D b :=
  Node.finishCharts a price left cross right reject ret gap tail h charts wide pc good margin deg (Nat.lt_succ_self _)

end
#print axioms Node.runCharts

end PortStrips
