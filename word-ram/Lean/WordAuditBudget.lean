import WordGaugeSweep
import WordRegisters
import WordSourceDriver
import WordAuditScan
import WordAuditRead
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
open WordOrbit (Invoice Chain slots)
open WordRelative.Source (Phase Journal contactAt)
open FiveIndexCost (depth)
variable {ts : List (Tick F P)} {ls : List (Invoice F P)}
  {c0 : Cursor sc u}

open PortChart.Exit.Reopen.Gauge.Word
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open WordRAM (atReg Small Mem Env Exec)
open WordRAM.GaugeClass (build)
variable {bits : Nat} {mem : Mem bits} {env : Env bits}

/-- The actual terminal classifier on every phase. Inputs are the
placed digit cells, not a hypothesis that the classifier is correct. -/
theorem gauge (ph : Phase c0 ls)
    (mreg : atReg env .labels (pool (contactAt c0).x.harvest).length)
    (nreg : atReg env .width (grand u)) (room : Small bits 16)
    (data : ∀ i<(pool (contactAt c0).x.harvest).length,∀ d<grand u,
      WordRAM.get mem .digit i d 0=chars sc (grand u) (contactAt c0).x.harvest i d) :
    let x:=(contactAt c0).x
    let h:=x.harvest
    ∃ y ok c, Exec mem env build y c ∧ Answers h y ok ∧
      (replay h x.routes ok).tray = post h x.routes ∧
      (replay h x.routes ok).table = nextRoutes h x.routes ∧
      c+11*(readTape h x.routes ok).length ≤ 8+75*grand u+380*(grand u*grand u) := by
  intro x h
  obtain ⟨D,E,bs,ts,t,p⟩:=ph.trace
  obtain ⟨r,st,_⟩:=p.accounts.1.driven.path.last t
  have act:=(renewal r p.accounts.1.contact).restart
  obtain ⟨label,e⟩:=st
  have car:carried u h.ledger:=⟨_,label,e.hist.place,e.hist.valid.final⟩
  obtain ⟨y,ok,c,run,ans,f⟩:=charged act.contact act.busy r.state.folios.indexed car
    mreg nreg room data
  obtain ⟨tray,tbl,_,q⟩:=f x.routes
  exact ⟨y,ok,c,run,ans,tray,tbl,q⟩
#print axioms gauge


/-- Slots used for per-event labels plus both checkpoint copies. -/
def stored (x y:Sheet F P) (ls:List (Invoice F P)) (d:Nat) :=
  WordOrbit.reserve x+slots ls d+WordOrbit.reserve y

/-- The tree-height input and term cap are explicit. The probe component
here covers opening only; other comparators do not silently fit into it. -/
def tariff (u:Input F P) (sc:Scalars P) (x y:Sheet F P)
    (ls:List (Invoice F P)) (d r w k:Nat) :=
  let ts:=ls.map Invoice.tick
  let rows:=fromPrices sc u ts
  let m:=stored x y ls d
  WordBudget.bill (grand u) r w m k (probes rows) (slots ls d) (dense rows + reads ts y)

def slack (u:Input F P) (d:Nat) := 2048*(d+depth (6*grand u)+1)
def quota (u:Input F P) (d s:Nat) :=
  let n:=grand u
  let l:=slack u d
  10*(n*n*s*l*l*l)

variable {d s r w k:Nat}
theorem phase_account (p:Chain a D y E bs ts ls)
    (track:Tracked u x D) (busy:0<x.debt u) (positive:0<grand u) (hs:1≤s)
    (blocks:r≤s) (width:w≤s) (terms:k≤slack u d) :
    tariff u sc x y ls d r w k ≤ quota u d s := by
  have facts:=p.accounts.1
  have read:=(facts.read_cost track busy).1
  obtain ⟨_,q,m⟩:=facts.door_cost track busy
  have ins:=p.cap track busy d
  have reg:=p.copies track busy d
  dsimp only [tariff]
  rw [p.accounts.2.2,facts.actual]
  refine WordBudget.phase positive hs (show 1≤slack u d by unfold slack;omega)
    blocks width ?_ terms ?_ ?_ ?_
  · unfold stored slack
    rw [Nat.mul_left_comm _ 2048]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at reg ⊢
    omega
  · unfold slack
    rw [Nat.mul_left_comm _ 2048]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at q ⊢
    omega
  · unfold slack
    rw [Nat.mul_left_comm _ 2048]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at ins ⊢
    omega
  · unfold slack
    rw [Nat.mul_left_comm _ 2048]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at m ⊢
    omega
#print axioms phase_account

/-- Prefixes are indexed by actual cursors, so the last and first price
readouts cannot be substituted by other terminal witnesses. -/
inductive Charged (d r w k:Nat) : Cursor sc u → List (List (Invoice F P)) → Nat → Prop where
  | finish {c:Cursor sc u} {is:List (Invoice F P)} (now:Phase c is)
      (stop:(WordRelative.Source.after c).debt u=0) :
    Charged d r w k c [is] (tariff u sc c.x (contactAt c).x is d r w k)
  | stage {c:Cursor sc u} {is:List (Invoice F P)} {tail:List (List (Invoice F P))} {m:Nat}
      (now:Phase c is) (busy:0<(WordRelative.Source.after c).debt u)
      (rest:Charged d r w k (WordRelative.Source.next c busy) tail m) :
    Charged d r w k c (is::tail) (tariff u sc c.x (contactAt c).x is d r w k+m)

theorem journey {answer:Option (ParityLayout.Pairs Nat)} {logs:List (List (Invoice F P))}
    (log:Journal c0 logs answer) (positive:0<grand u) (hs:1≤s)
    (blocks:r≤s) (width:w≤s) (terms:k≤slack u d) :
    ∃m, Charged d r w k c0 logs m ∧ m≤logs.length*quota u d s := by
  have pay:∀(c:Cursor sc u) is,Phase c is→
      tariff u sc c.x (contactAt c).x is d r w k≤quota u d s:=by
    intro c is now
    obtain ⟨_,_,_,_,track,p⟩:=now.trace
    exact phase_account p track c.busy positive hs blocks width terms
  induction log with
  | endAt now stop =>
    exact ⟨_,.finish now stop,by simpa using pay _ _ now⟩
  | moreAt now live _ ih =>
    obtain ⟨m,his,le⟩:=ih
    refine ⟨_,.stage now live his,?_⟩
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ (quota u d s)]
    exact Nat.add_le_add (pay _ _ now) le

#print axioms journey
end WordAudit
