import BoardChronicleTied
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

theorem advanceTie (h : Charged t D R d S s x r A rs E c prev)
    (old:PortEpoch.Tied D c) (paid : Good c.ledger (c.now D))
    (m : Decision t D R d S s y r A rs E (c.advance δ) i j)
    (nn : 0≤δ) (date : h.ready.state.page.timed D.sc=some δ)
    (wide : 128≤header t) (neg : ¬test y (.le 36 37)) :
    ∃ b z,Runs D.sc D.u (PortRole.rise t) y z (886*D.N+159) ∧
      Charged t D R d S s z r A rs E b c.ledger ∧ b.desk.stock<c.desk.stock ∧ Good b.ledger (b.now D) ∧ PortEpoch.Tied D b := by
  obtain ⟨z,r,after,hist,less⟩ := m.rise wide neg
  have step : Step h.ready.state.page.shot after.state.page.shot := exactStep nn date hist
  have ready := after.issue h.history rfl step
  have no := (m.atHit.pi neg).1
  have rest : (c.advance δ).desk.stock≤c.desk.stock := by
    rw [Desk.stock,Desk.stock,show (c.advance δ).desk.waiting=c.desk.waiting from rfl,no]
    simp
  refine ⟨_,z,r,ready,Nat.lt_of_lt_of_le less rest,⟨?_,paid.2⟩,
    (let w:=(old.advance h.ready.state.circuit.phase nn).awake m.atHit.circuit.phase (m.atHit.pi neg).2; ⟨w.chart,w.forest⟩)⟩
  change adds c.ledger.log.edits ≤ space (((c.advance δ).wake i j).now D)
  rw [sameCap]
  exact paid.1

theorem tieChase (wide : 128≤header t) (h : Charged t D R d S s x r A rs E c prev)
    (old:PortEpoch.Tied D c) (small : Good c.ledger (c.now D))
    (d₁ : Decision t D R d S s y r A rs E (c.advance δ) i j)
    (nn : 0≤δ) (date : h.ready.state.page.timed D.sc=some δ)
    (k : Nat) (lt : c.desk.stock<k) :
    ∃ z b i' j' m,Runs D.sc D.u (chase t) y z m ∧
      toll t D h.ready.state.page.shot+m≤charge t D prev b.ledger ∧
      Finale t D R d S s z r A rs E b prev i' j' ∧ Good b.ledger (b.now D) ∧ PortEpoch.Tied D b := by
  induction k generalizing prev c x y i j δ with
  | zero => omega
  | succ k ih =>
    obtain ⟨inc,ext,size⟩ := exactCharge h
    have cap := stepCharge h
    have ge : D.N≤weight D h.ready.state.page.shot := Nat.le_add_right _ _
    have eq : c.ledger.log.edits=prev.log.edits := by rw [h.paid];rfl
    have qr : c.ledger.log.queries=prev.log.queries := by rw [h.paid];rfl
    by_cases meet : test y (.le 36 37)
    · have result : Finale t D R d S s y r A rs E (c.advance δ) prev i j := by
        refine ⟨d₁,d₁.atHit.pp meet,h.history.valid,ext,size,?_,
          ⟨h.ready.state.page,⟨h.history.valid,h.history.log⟩,δ,nn,date,rfl⟩,eq,qr⟩
        change amount D prev+D.N≤amount D c.ledger
        omega
      refine ⟨y,c.advance δ,i,j,1,Runs.stop D.sc D.u meet _,?_,result,small,old.advance h.ready.state.circuit.phase nn⟩
      change toll t D h.ready.state.page.shot+1≤charge t D prev c.ledger
      omega
    obtain ⟨next,w,r₁,paid,drop,more,carry⟩ := advanceTie h old small d₁ nn date wide meet
    obtain ⟨v,l,o,δ',s₁,nn',date',d₂⟩ := paid.ready.advance wide
    change Runs D.sc D.u (select t) w v (toll t D paid.ready.state.page.shot) at s₁
    obtain ⟨z,b',i',j',m,s₂,p,out,gt⟩ := ih paid carry more d₂ nn' date' (by omega)
    have total := telescope t (show amount D prev≤amount D c.ledger from by omega) out.scan
    refine ⟨z,b',i',j',_,Runs.again meet (r₁.seq s₁) s₂,?_,
      ⟨out.here,out.pair,out.valid,extendMore ext out.grows,Nat.lt_trans size out.size,?_,
      out.moment,out.edits.trans eq,out.queries.trans qr⟩,gt⟩
    · rw [←total]
      omega
    have a := out.scan
    omega

theorem tieDrive (wide : 128≤header t) (h : Charged t D R d S s x r A rs E c prev)
    (old:PortEpoch.Tied D c) (small : Good c.ledger (c.now D)) :
    ∃ y b i j,Runs D.sc D.u (drive t) x y (charge t D prev b.ledger) ∧
      Finale t D R d S s y r A rs E b prev i j ∧ Good b.ledger (b.now D) ∧ PortEpoch.Tied D b := by
  obtain ⟨z,i,j,δ,k,nn,date,p⟩ := h.ready.advance wide
  obtain ⟨y,b,i₀,j₀,_,r₁,e,q⟩ := tieChase wide h old small p nn date _ (Nat.lt_succ_self _)
  exact ⟨y,b,i₀,j₀,(k.seq r₁).mono e,q⟩


#print axioms tieDrive

theorem Node.afterTie (h : Node t D R d S s x r A rs E c i j)
    (charts:PortEpoch.Tied D c) (pool:c.pool=k::ys)
    (wide : 128≤header t) (same : c.desk.ancestorAt i=c.desk.ancestorAt j)
    (held : x.index (scratch D.u.n R)=2*k)
    (charge : Prices t D.u y (rolled c i j k).desk)
    (sign : Signed D.u.n R y (rolled c i j k).desk (tagged c i j k))
    (fixed : Static D.u.n R x y)
    (paid : SweepReturn t D.u R d S v out y (marked c i j k r) c.log ys
      (branchAt D.u c i j) D.sc A rs E (rolled c i j k) (tagged c i j k))
    (old : c.ledger.log.outer=v.log.outer) (good : Good v (pending D.u (branchAt D.u c i j))) :
    ∃ z b i' j',Runs D.sc D.u (PortStrips.resume t) y z (resumeFee t D v b.ledger) ∧
      Reach t D R d S out z (marked c i j k r) A rs E b v i' j' ∧ Good b.ledger (b.now D) ∧ PortEpoch.Tied D b := by
  obtain ⟨u,l,h₁,e,line,_,ar,purse,_⟩ := h.follow wide same held charge sign fixed paid old
  have valid : Good l.ledger (l.now D) := by
    unfold Cycle.now
    rw [ar,e.paid]
    exact good
  have carried:PortEpoch.Tied D l:=by
    have m:=h.meeting same
    have st:=m.prepared.loaded.stock.toReady
    rw [pool] at st
    have fresh:=(st.fresh (c.desk.indexedFork i j)).1
    rw [m.session.desk] at fresh
    exact charts.physical m.phase m.clear h.hit same fresh line purse
  obtain ⟨z,b,i',j',h₂,fin,stable⟩ := tieDrive wide e carried valid
  obtain ⟨g,h₃,w,flag⟩ := fin.test wide
  exact ⟨g,b,i',j',h₁.seq (h₂.seq h₃),⟨w,flag,fin.valid,fin.grows,fin.size,fin.whole,fin.edits,fin.queries⟩,stable⟩


#print axioms Node.afterTie

theorem Node.roundTie (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (left : Program) (cross : Nat) (right : Program) (reject ret : Nat) (gap tail : Program)
    (h : Node a.tab D R d S s x r A rs E c i j) (charts:PortEpoch.Tied D c) (wide : 128≤header a.tab)
    (pc : x.pc=inlet a price left) (same : c.desk.ancestorAt i=c.desk.ancestorAt j)
    (good : Good c.ledger (c.now D)) (margin : minimum a≤fuel) (deg : Nat) :
    ∃ y, ∃ b : Cycle F P, ∃ out r' i' j' n, Segment (step (here a price left cross right reject ret gap tail) D.sc D.u) x y n ∧
      n≤debit a D fuel deg c.ledger b.ledger ∧ y.pc=land b.line i' j' (inlet a price left) cross ∧
      Node a.tab D R d S out y r' A rs E b i' j' ∧ Good b.ledger (b.now D) ∧
      Extends c.ledger b.ledger ∧ size c.ledger<size b.ledger ∧ PortEpoch.Tied D b := by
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
    before.afterTie (v:=fresh) (ys:=ys) (k:=k) charts stock wide same (held _ _ stock) prices values frame next rfl afterBill
  obtain ⟨z,n₂,run₂,r₂,dest,node⟩ := leavePC a price left cross right reject ret gap tail instr reach wide where₁
  have sum := debitAdd a D fuel deg h.valid cert reach.cert extended reach.grows
  have aux := Reach.pay a reach margin deg
  refine ⟨z,b,out,marked c i j k r,l,m,_,join (join e run₁) run₂,?_,dest,node,clean,
    extendMore extended reach.grows,Nat.lt_trans more reach.size,nextCharts⟩
  change debit a D fuel deg c.ledger fresh + debit a D fuel deg fresh b.ledger ≤ _ at sum
  omega

#print axioms Node.roundTie

open PortBill (ceiling)
section
variable (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (left : Program) (cross : Nat) (right : Program) (reject ret : Nat) (gap tail : Program)
    (h : Node a.tab D R d S s x r A rs E c i j) (charts:PortEpoch.Tied D c) (wide : 128≤header a.tab)
    (pc : x.pc=land c.line i j (inlet a price left) cross)
    (good : Good c.ledger (c.now D)) (margin : minimum a≤fuel) (deg : Nat)

include h charts wide pc good margin in
theorem Node.finishTie (room : (diff (ceiling D.u.n) (spent D.u.n c.ledger)).scan<k) :
    ∃ y, ∃ b : Cycle F P, ∃ out r' i' j' n, Segment (step (here a price left cross right reject ret gap tail) D.sc D.u) x y n ∧
      n≤debit a D fuel deg c.ledger b.ledger ∧ y.pc=cross ∧
      Cross a.tab D R d S out y r' A rs E b i' j' ∧ Extends c.ledger b.ledger ∧ PortEpoch.Tied D b := by
  induction k generalizing s x r c i j with
  | zero => omega
  | succ k ih =>
    by_cases same : c.desk.ancestorAt i=c.desk.ancestorAt j
    · have start : x.pc=inlet a price left := pc.trans (ite_eq_left same)
      obtain ⟨y,b,out,r',i',j',n₁,run₁,pay₁,pc',node,clean,grow,strict,carried⟩ :=
        Node.roundTie a price left cross right reject ret gap tail h charts wide start same good margin deg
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
theorem Node.runTie :
    ∃ y, ∃ b : Cycle F P, ∃ out r' i' j' n, Segment (step (here a price left cross right reject ret gap tail) D.sc D.u) x y n ∧
      n≤debit a D fuel deg c.ledger b.ledger ∧ y.pc=cross ∧
      Cross a.tab D R d S out y r' A rs E b i' j' ∧ Extends c.ledger b.ledger ∧ PortEpoch.Tied D b :=
  Node.finishTie a price left cross right reject ret gap tail h charts wide pc good margin deg (Nat.lt_succ_self _)

end
#print axioms Node.runTie

variable {orig : Ctrl F P} {boot : PortRosterBootPC.Ready t price D orig}
open PortAtlas (Panel Actual Evidence)
open PortScanRecovered (start)
open PortPivot (normalized)
open SinglePortStart (ordinary units)
open ParityBud (ends)

open PortOrder (Emit spare Turn Fixed guardAt avoidAt firstReg secondReg side tag inRange exactRange
  headEq weakOrder tailList)
open PortController (span)
open ParityPriceDigits (count)
variable {row : Bool} {reg : Nat} {data : List Nat}

open PortOrder (Observed)
open PortOrderPanel (resume)
variable {prior₀ : PortRosterBootPC.Ready a₀.tab price D orig}


theorem leadTie (wide : 128≤header t) (h : PortOrder.Observed boot δ x i j trees) :
    ∃ y b i' j', Runs D.sc D.u (lead t) x y (leadFee t D (PortZeroBill.log boot) b.ledger) ∧
      Reach t D (orig.index 2) D.d (labels D) (start D) y (roster D)
      (normalized D.u) D.u.rows (ends (ordinary D.u ++ units D.u)) b (PortZeroBill.log boot) i' j' ∧
      Good b.ledger (b.now D) ∧ PortEpoch.Tied D b := by
  obtain ⟨v,b,l,m,e,n,f,ok⟩ := PortAtlas.chartsFirst wide h
  obtain ⟨z,u,pre,g⟩ := place n f wide
  obtain ⟨y,k,r,test⟩ := pre.testRoots wide
  exact ⟨y,b,l,m,e.seq (u.seq k),⟨r,test,n.valid,n.grows,n.size,n.whole,f.edits,f.reads⟩,g,ok,PortChart.Exit.Chronicle.cold n.atHit.toPanel.blank⟩

theorem entryTie (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (cross : Nat) (right : Program) (reject ret : Nat) (gap tail : Program)
    {prior₀ : PortRosterBootPC.Ready a.tab price D orig}
    (h : Observed prior₀ δ x i j trees) (wide : 128≤header a.tab)
    (pc : x.pc=PortOrderPanel.resume a price)
    (margin : minimum a≤fuel) (deg : Nat) :
    ∃ y, ∃ b : Cycle F P, ∃ i' j' n,
      Segment (step (body a price reject ret (linked a price cross right) gap tail) D.sc D.u) x y n ∧
      n≤debit a D fuel deg (PortZeroBill.log prior₀) b.ledger ∧
      y.pc=land b.line i' j' (inlet a price (prefixAt a price cross)) cross ∧
      Node a.tab D (orig.index 2) D.d (labels D) (start D) y (roster D)
        (normalized D.u) D.u.rows (ends (ordinary D.u ++ units D.u)) b i' j' ∧
      Good b.ledger (b.now D) ∧ Extends (PortZeroBill.log prior₀) b.ledger ∧
      size (PortZeroBill.log prior₀)<size b.ledger ∧ PortEpoch.Tied D b := by
  obtain ⟨v,b,l,m,run,out,g,ok⟩ := leadTie wide h
  have trueEdge : test v (.le 18 11) → land b.line l m (nextPC a price) cross=cross := by
    intro e
    simp only [land,out.flag.mp e,↓reduceIte]
  have falseEdge : ¬test v (.le 18 11) → land b.line l m (nextPC a price) cross=nextPC a price := by
    intro e
    have p : b.desk.ancestorAt l=b.desk.ancestorAt m := Decidable.of_not_not (mt out.flag.mpr e)
    simp only [land,p,↓reduceIte]
  obtain ⟨n,w,k⟩ := PortSplitPC.segment a price reject ret cross (nextPC a price)
    (PortOrderProgram.left a price) (more a price (prefixAt a price cross) cross right)
    gap tail (.le 18 11) run (pc.trans (PortOrderProgram.entry a price).symm) _ trueEdge falseEdge
  rw [linkedEq] at w
  exact ⟨_,b,l,m,n,w,Nat.le_trans k (entryPay a (c:=b) out.whole margin deg),
    by rw [←nextEq];rfl,out.node.relocate wide _,g,out.grows,out.size,ok⟩

#print axioms entryTie

theorem firstTie (a : Recipe .rect (2*K) (4*K+1)) (price : Cmd)
    (cross : Nat) (right : Program) (reject ret : Nat) (gap tail : Program)
    {prior₀ : PortRosterBootPC.Ready a.tab price D orig}
    (h : Observed prior₀ δ x i j trees) (wide : 128≤header a.tab)
    (pc : x.pc=PortOrderPanel.resume a price)
    (margin : minimum a≤fuel) (deg : Nat) :
    ∃ y, ∃ b : Cycle F P, ∃ out r l m n,
      Segment (step (body a price reject ret (linked a price cross right) gap tail) D.sc D.u) x y n ∧
      n≤debit a D fuel deg (PortZeroBill.log prior₀) b.ledger ∧
      Found prior₀ b out y r l m cross ∧ PortEpoch.Tied D b := by
  obtain ⟨v,c,l,m,n,g,u,p,e,good,ext,sm,charts⟩ := entryTie a price cross right reject ret gap tail h wide pc margin deg
  obtain ⟨y,b,out,r,i',j',w,run,pay,atEnd,last,budget,carried⟩ :=
    Node.runTie a price (prefixAt a price cross) cross right reject ret gap tail e charts wide p good margin deg
  have prior := (PortZeroBill.saved prior₀).1
  have priceTag := debitAdd a D fuel deg prior e.valid last.toNode.valid ext budget
  have mono : size c.ledger≤size b.ledger := by
    unfold size
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add budget.edits.length_le
      budget.reads.length_le) budget.outer.length_le) budget.inner.length_le
  exact ⟨y,b,out,r,i',j',_,join g run,
    Nat.le_trans (by rw [Nat.add_comm];exact Nat.add_le_add u pay) priceTag,
    ⟨last,atEnd,extendMore ext budget,Nat.lt_of_lt_of_le sm mono⟩,carried⟩

#print axioms firstTie
end PortStrips
