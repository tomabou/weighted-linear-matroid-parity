import PortStripsCharge
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word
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

open PortChart (loop)
def steps (t : Table) := PortRole.rise t ;;ₚ select t
def chase (t : Table) := loop (.le 36 37) (steps t)
def drive (t : Table) := select t ;;ₚ chase t

structure Finale (t : Table) (D : Job F P) (R : Nat) (d : Bid) (S : Labels)
    (s : Store F) (x : Ctrl F P) (r : Roster) (A : L→Nat→F) (rs : List L) (E : List Nat)
    (c : Cycle F P) (prev : PortPrefix.Book F P) (i j : Nat) : Prop where
  here : Decision t D R d S s x r A rs E c i j
  pair : c.desk.meet=some (i,j)
  valid : Certified D.u.m D.u.n c.ledger
  grows : Extends prev c.ledger
  size : PortPrefix.size prev<PortPrefix.size c.ledger
  whole : amount D prev+D.N≤amount D c.ledger
  moment : ∃ page : Sample F P, Tail D c page.shot ∧
    ∃ δ,0≤δ ∧ page.timed D.sc=some δ ∧ c.log=page.s.tick δ
  edits : c.ledger.log.edits=prev.log.edits
  queries : c.ledger.log.queries=prev.log.queries

theorem Finale.scan (h : Finale t D R d S s x r A rs E c prev i j) :
    amount D prev≤amount D c.ledger := Nat.le_trans (Nat.le_add_right _ _) h.whole

theorem Finale.issue (h : Finale t D R d S s x r A rs E c prev i j)
    {s' : Store F} {r' : Roster}
    (after : Done t D R d S s' y r' A rs E b) (hist : BoardCalendar.History D.sc c.log b.log)
    (same : c.ledger.log.outer=b.ledger.log.outer) :
    Charged t D R d S s' y r' A rs E (b.stamp after.state.page.shot) b.ledger := by
  obtain ⟨page,tail,δ,nn,date,eq⟩ := h.moment
  rw [eq] at hist
  exact after.issue tail same (exactStep nn date hist)

theorem chaseRun (wide : 128≤header t) (h : Charged t D R d S s x r A rs E c prev)
    (d₁ : Decision t D R d S s y r A rs E (c.advance δ) i j)
    (nn : 0≤δ) (date : h.ready.state.page.timed D.sc=some δ)
    (k : Nat) (lt : c.desk.stock<k) :
    ∃ z b i' j' m,Runs D.sc D.u (chase t) y z m ∧
      toll t D h.ready.state.page.shot+m≤charge t D prev b.ledger ∧
      Finale t D R d S s z r A rs E b prev i' j' := by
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
      refine ⟨y,c.advance δ,i,j,1,Runs.stop D.sc D.u meet _,?_,result⟩
      change toll t D h.ready.state.page.shot+1≤charge t D prev c.ledger
      omega
    obtain ⟨next,w,r₁,paid,drop⟩ := h.wake d₁ nn date wide meet
    obtain ⟨v,l,o,δ',s₁,nn',date',d₂⟩ := paid.ready.advance wide
    change Runs D.sc D.u (select t) w v (toll t D paid.ready.state.page.shot) at s₁
    obtain ⟨z,b',i',j',m,s₂,p,out⟩ := ih paid d₂ nn' date' (by omega)
    have total := telescope t (show amount D prev≤amount D c.ledger from by omega) out.scan
    refine ⟨z,b',i',j',_,Runs.again meet (r₁.seq s₁) s₂,?_,
      out.here,out.pair,out.valid,extendMore ext out.grows,Nat.lt_trans size out.size,?_,
      out.moment,out.edits.trans eq,out.queries.trans qr⟩
    · rw [←total]
      omega
    have a := out.scan
    omega

theorem driveRun (wide : 128≤header t) (h : Charged t D R d S s x r A rs E c prev) :
    ∃ y b i j,Runs D.sc D.u (drive t) x y (charge t D prev b.ledger) ∧
      Finale t D R d S s y r A rs E b prev i j := by
  obtain ⟨z,i,j,δ,k,nn,date,p⟩ := h.ready.advance wide
  obtain ⟨y,b,i₀,j₀,_,r₁,e,q⟩ := chaseRun wide h p nn date _ (Nat.lt_succ_self _)
  exact ⟨y,b,i₀,j₀,(k.seq r₁).mono e,q⟩

#print axioms Finale.issue
#print axioms driveRun
end PortStrips
