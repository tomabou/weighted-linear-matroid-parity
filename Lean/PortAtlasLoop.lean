import PortAtlasCharge
/-! A single finite WHILE body, ending at the first PP collision.
The induction is only a proof of termination and total machine cost;
its decreasing parameter does not occur in the instruction tape. -/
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


def steps (t : Table) := PortRole.rise t ;;ₚ decideNext t
def chase (t : Table) := loop (.le 36 37) (steps t)
def drive (t : Table) := decideNext t ;;ₚ chase t

structure Finale (t : Table) (D : Job F P) (orig : Ctrl F P) (before : PortPrefix.Book F P)
    (c : Cycle F P) (x : Ctrl F P) (i j : Nat) : Prop where
  atHit : Tagged t D orig c (c.now D) x i j
  pair : c.desk.meet=some (i,j)
  valid : Certified D.u.m D.u.n c.ledger
  grows : Extends before c.ledger
  size : PortPrefix.size before<PortPrefix.size c.ledger
  whole : amount D before+D.N≤amount D c.ledger

theorem Finale.scan (h : Finale t D orig q₁ c x i j) :
    amount D q₁≤amount D c.ledger := Nat.le_trans (Nat.le_add_right _ _) h.whole

theorem chaseRun (wide : 128≤header t) (h : Charged t D orig q₁ c x)
    (d : Decision h.ready b y i j) (k : Nat) (lt : c.desk.stock<k) :
    ∃ z b' i' j' m,Runs D.sc D.u (chase t) y z m ∧
      toll t D h.ready.sample.shot+m≤charge t D q₁ b'.ledger ∧
      Finale t D orig q₁ b' z i' j' := by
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
      exact ⟨y,b,i,j,1,Runs.stop D.sc D.u meet _,by rw [d.ledger];omega,result⟩
    obtain ⟨next,w,r,s,drop⟩ := d.wake h.history wide meet
    obtain ⟨b₂,v,l,o,s₁,f⟩ := s.ready.decide wide
    obtain ⟨z,b',i',j',m,s₂,p,out⟩ := ih s f (by omega)
    have total := telescope t (show amount D q₁≤amount D c.ledger from by omega) out.scan
    refine ⟨z,b',i',j',_,Runs.again meet (r.seq s₁) s₂,?_,
      out.atHit,out.pair,out.valid,extendMore ext out.grows,Nat.lt_trans size out.size,?_⟩
    · rw [←total]
      omega
    have a := out.scan
    omega

theorem driveRun (wide : 128≤header t) (h : Charged t D orig q₁ c x) :
    ∃ y b i j,Runs D.sc D.u (drive t) x y (charge t D q₁ b.ledger) ∧
      Finale t D orig q₁ b y i j := by
  obtain ⟨a,z,r,s,j,d⟩ := h.ready.decide wide
  obtain ⟨y,b,i₀,j₀,_,r₁,e,q⟩ := chaseRun wide h d _ (Nat.lt_succ_self _)
  exact ⟨y,b,i₀,j₀,(j.seq r₁).mono e,q⟩

theorem firstPP (wide : 128≤header t) (h : PortOrder.Observed boot δ x i j trees) :
    ∃ y b i₀ j₀,Runs D.sc D.u (drive t) x y (charge t D (PortZeroBill.log boot) b.ledger) ∧
      Finale t D orig (PortZeroBill.log boot) b y i₀ j₀ :=
  driveRun wide (initial h)

#print axioms driveRun
#print axioms firstPP
end PortAtlas
