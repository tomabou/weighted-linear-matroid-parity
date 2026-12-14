import BoardEpochBoot
namespace PortAtlas
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortRecordStart (Banks output roles)
open PortFreshBank (Space)
open PortScanArena (Arena Protected)
open StencilRelink (Buffer)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open StencilPort (header)
open PortLaunch.Records (base)
open ForestLine.Executable (Desk)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd}
open PortFreshBank (top)
open PortScanArena (mark)
open PortChart.Replay (Untouched hop jumped hopRun many manyRun)
variable {u : Input F P} {i j p q n m R : Nat}
open PortRole (Plan Rebuilt rebuild task)
open PortLaunch.Records (ptr Item)
open PortSeedPair (floor plant pad)
open PortScanTariff (packet)
open PortCold (Sealed)
variable {a : Desk F P} {prior : Request t price D x}
open PortLaneProofBill (orient)
open PortClockShift (snapshot snapshotRun pair)
variable {e : Nat×Nat} {v w : Ctrl F P}
open ParityPrice (Lex half)
open PortRole (bank bits armAt)
open PortClockShift (code shifted halve atHalf sweepRun delta cache)
open PortAtlasShift (role)
variable {δ : Lex P}
open PortClip (Circuit Tags)
open ForestLine.Executable (Frontline)
open PortChart.Exit (Books)
open PortPulse (Archive)
open PortLedger (Record)
open BoardCalendar (Log)
open PortPivot (Bid)
open PortRoster (Roster)
variable {J : Type} {A : J→Nat→F} {rs : List J} {E xs : List Nat}
  {f : Frontline F P} {s : FiveStore.Store F} {d : Bid} {S : Labels}
  {r : Roster} {book : PortPrefix.Book F P} {rec : Record}
  {q₀ : Log F P} {ac : Archive} {w₀ : Books P} {sc : Scalars P}
open PortScanRecovered (labels roster)
open PortOrder (Order)
open PortLaunch (orderedR orderedC canonicalAxes)
open ParityGuard (Closed)
open PortZero (post)
open PortChart.Exit.Sweeper (Clear)
open PortClip (noted)
open BoardCalendar (Sample)
open PortOuterDebit (put)
variable {orig : Ctrl F P}
variable {c : Cycle F P}
open FiveScanOuter (Snapshot Chain Step)
open PortPrefix (Certified Extends size)
open PortLedger (UniqueIn)
open PortBill (lines)
open PortClip (Linked)
open PortFreshLog (Stock)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortZeroBill (note)
variable {boot : PortRosterBootPC.Ready t price D orig} {b : Cycle F P}
open PortOrder (Bridge Branch ReadFrame contact)
open PortClockShift (Stable)
variable {lft rgt : Nat}
open PortPrefix (spent diff)
variable {q₁ q₂ q₃ : PortPrefix.Book F P}



open PortStrips (Moment Good)

open PortEpoch (Complete)
theorem Decision.wakeCharts {h : Pending t D orig c x} (d : Decision h b y i j)
    (charts:Complete D c) (history : Tail D c h.sample.shot) (wide : 128≤header t) (k : ¬test y (.le 36 37)) :
    ∃ c' z,Runs D.sc D.u (PortRole.rise t) y z (886*D.N+159) ∧
      Charged t D orig c.ledger c' z ∧ c'.desk.stock<c.desk.stock ∧ Complete D c' := by
  obtain ⟨no,disc⟩ := d.real.pi k
  obtain ⟨z,r,v,event,le⟩ := d.real.toPanel.rise wide d.real.raw no disc
  have rest : b.desk.stock≤c.desk.stock := by
    rw [Desk.stock,Desk.stock,d.waiting,no]
    simp
  obtain ⟨δ,nn,timed,eq⟩ := d.dated
  have link : Step h.sample.shot v.sample.shot := by
    apply exactStep nn timed
    change BoardCalendar.History D.sc (c.log.tick δ) (b.wake i j).log
    rw [←eq]
    exact event
  have same : c.ledger=(b.wake i j).ledger := d.ledger.symm
  obtain ⟨after,tail,_,_⟩ := issue v history same link
  refine ⟨_,z,r,⟨after,tail,?_⟩,Nat.lt_of_lt_of_le le rest,?_⟩
  · change put (b.wake i j).ledger v.sample.shot=put c.ledger after.sample.shot
    rw [←same];rfl
  exact (d.charts charts).awake d.real.toPanel.actual.phase disc
theorem chartsChase (wide : 128≤header t) (h : Charged t D orig q₁ c x)
    (charts:Complete D c) (d : Decision h.ready b y i j) (k : Nat) (lt : c.desk.stock<k) :
    ∃ z b' i' j' m,Runs D.sc D.u (chase t) y z m ∧
      toll t D h.ready.sample.shot+m≤charge t D q₁ b'.ledger ∧
      Finale t D orig q₁ b' z i' j' ∧ Evidence D q₁ b' ∧ Complete D b' := by
  induction k generalizing q₁ c b x y i j with
  | zero => omega
  | succ k ih =>
    obtain ⟨inc,ext,size⟩ := exactCharge h
    have cap := stepCharge h
    have ge : D.N≤weight D h.ready.sample.shot := Nat.le_add_right _ _
    by_cases meet : test y (.le 36 37)
    · have result : Finale t D orig q₁ b y i j := by
        refine ⟨d.real,d.real.pp meet,?_,?_,?_,?_⟩
        · rw [d.ledger];exact h.history.valid
        · rw [d.ledger];exact ext
        · rw [d.ledger];exact size
        rw [d.ledger];omega
      exact ⟨y,b,i,j,1,Runs.stop D.sc D.u meet _,by rw [d.ledger];omega,result,
        ⟨⟨h.ready.sample,⟨result.valid,by rw [d.ledger];exact h.history.log⟩,d.dated⟩,
          by rw [d.ledger,h.paid];rfl,by rw [d.ledger,h.paid];rfl⟩,d.charts charts⟩
    obtain ⟨next,w,r,s,drop,nextCharts⟩ := d.wakeCharts charts h.history wide meet
    obtain ⟨b₂,v,l,o,s₁,f⟩ := s.ready.decide wide
    obtain ⟨z,b',i',j',m,s₂,p,out,ev,ok⟩ := ih s nextCharts f (by omega)
    have total := telescope t (show amount D q₁≤amount D c.ledger from by omega) out.scan
    refine ⟨z,b',i',j',_,Runs.again meet (r.seq s₁) s₂,?_,
      ⟨out.atHit,out.pair,out.valid,extendMore ext out.grows,Nat.lt_trans size out.size,?_⟩,
      ⟨ev.moment,by rw [ev.edits,h.paid];rfl,by rw [ev.reads,h.paid];rfl⟩,ok⟩
    · rw [←total]
      omega
    have a := out.scan
    omega

theorem chartsDrive (wide : 128≤header t) (h : Charged t D orig q₁ c x) (charts:Complete D c) :
    ∃ y b i j,Runs D.sc D.u (drive t) x y (charge t D q₁ b.ledger) ∧
      Finale t D orig q₁ b y i j ∧ Evidence D q₁ b ∧ Complete D b := by
  obtain ⟨a,z,r,s,j,d⟩ := h.ready.decide wide
  obtain ⟨y,b,i₀,j₀,_,r₁,e,q⟩ := chartsChase wide h charts d _ (Nat.lt_succ_self _)
  exact ⟨y,b,i₀,j₀,(j.seq r₁).mono e,q⟩

theorem chartsFirst (wide : 128≤header t) (h : PortOrder.Observed boot δ x i j trees) :
    ∃ y b i₀ j₀,Runs D.sc D.u (drive t) x y (charge t D (PortZeroBill.log boot) b.ledger) ∧
      Finale t D orig (PortZeroBill.log boot) b y i₀ j₀ ∧ Evidence D (PortZeroBill.log boot) b ∧ Complete D b :=
  chartsDrive wide (initial h) (bootCharts h)

#print axioms chartsDrive

#print axioms chartsFirst

end PortAtlas
