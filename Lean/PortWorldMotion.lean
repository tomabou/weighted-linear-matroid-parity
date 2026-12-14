import PortWorldRead

/-! If no falling bud is active, a physical clock motion needs only
the two scalar halvings and one actual endpoint sweep. This proves
stored endpoint prices and logical block prices; it does *not* assert
a physical mirror of hidden blossom prices. -/
namespace PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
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

open PortRefresh (task period)
open PortClockShift (pair)
open PortLaneProofBill (orient)
open PortSignedCap (halveContact halveContactRun)
open PortDeadlineMerge (key)

def flow (t : Table) := halveContact ;;ₚ PortRefresh.tick t
def flowFee (n : Nat) := 2+(463*physical n+83)

theorem flowRun {e : Nat×Nat}
    (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (plan : Plan t u R x r f.desk) (wide : 128≤header t)
    (closed : Closed f.desk.s.g f.desk.shelf.M)
    (won : (FiveScan.run (task u.n f.desk none)).winner=some e)
    (hit : Hit f.desk u.n e x) :
    let δ := period sc u.n f.desk e
    ∃ y, Runs sc u (flow t) x y (flowFee u.n) ∧
      PortClockShift.pair y=orient (task u.n f.desk none) e ∧ y.field 1=FiveScan.lookup (task u.n f.desk none) e ∧
      key y 10=δ ∧
      Circuit t u R d S v s y r (q.tick δ) xs archive sc A rs E (f.shift δ) (w.tick f.desk f.mark δ) z₀ ∧
      Plan t u R y r (f.shift δ).desk ∧ 0<δ ∧
      f.desk.timed (w.cap f.desk f.mark) sc=some δ ∧
      ¬Closed (f.shift δ).desk.s.g (f.shift δ).desk.shelf.M := by
  intro δ
  obtain ⟨timed,pos,opened,_⟩ := PortRefresh.actualPeriod h plan closed won
  have geo := plan.geo wide
  obtain ⟨b,k,g⟩ := halveContactRun (sc:=sc) (u:=u) (x:=x)
  have priceB : Prices t u b f.desk := by
    intro i m
    rw [←plan.prices _ m]
    unfold key
    rw [g.keep _ (by unfold ptr;omega) (by unfold ptr;omega),
      g.keep _ (by unfold ptr;omega) (by unfold ptr;omega)]
  have p := plan.relocated (fun _ _=>congrFun g.idx _) priceB
  have fee : key b 10=δ := g.key.trans (congrArg (ParityPrice.half sc) hit.amount)
  obtain ⟨y,m,d,_,prices⟩ :=
    PortRefresh.tickRun sc p.space p.arena p.size wide p.bound p.words p.prices fee
  have exactI (j : Nat) (hi : j<10 ∨ 36<j) : y.index j=x.index j :=
    (d.fix j hi).trans (congrFun g.idx j)
  have landed := PortRefresh.keepPrices h wide (fun i hi=>exactI i (by omega))
    (d.field.trans g.field) (d.res.trans g.result)
  refine ⟨y,k.seq m,?_,(congrFun (d.field.trans g.field) _).trans hit.value,?_,
    landed.shift closed timed pos,p.bumped wide d prices,pos,timed,opened⟩
  · rw [PortClockShift.pair,exactI _ (by decide),exactI _ (by decide)]
    exact hit.labels
  unfold key
  rw [d.vals 10 (by decide) (.inl (by omega)), d.vals (10+1) (by decide) (.inl (by omega))]
  exact fee

def pulse (t : Table) := seek t ;;ₚ flow t
def costOf (t : Table) (n reads : Nat) :=
  (338*physical n+6*(reads+1))*packet t n

theorem pulseCost (t : Table) {n : Nat} (pos : 0<n) (reads : Nat) :
    allowance t n reads+flowFee n≤costOf t n reads := by
  have low := Nat.mul_le_mul_left (physical n) (show 68≤packet t n by unfold packet;omega)
  have many : 64≤physical n := by unfold physical;omega
  unfold allowance flowFee costOf
  rw [Nat.add_mul (330*physical n),Nat.add_mul (338*physical n),Nat.mul_assoc 330,Nat.mul_assoc 338]
  omega

theorem pulseRun (D : Job F P)
    (h : Circuit t D.u R d S v s x r q xs archive D.sc A rs E f w z₀)
    (plan : Plan t D.u R x r f.desk) (wide : 128≤header t)
    (limit : f.desk.shelf.axes.length≤4*(8*D.u.n))
    (closed : Closed f.desk.s.g f.desk.shelf.M) :
    ∃ e y, let δ := period D.sc D.u.n f.desk e
      Runs D.sc D.u (pulse t) x y (costOf t D.u.n (FiveScan.reads (task D.u.n f.desk none))) ∧
      (FiveScan.run (task D.u.n f.desk none)).winner=some e ∧
      PortClockShift.pair y=orient (task D.u.n f.desk none) e ∧ y.field 1=FiveScan.lookup (task D.u.n f.desk none) e ∧
      key y 10=δ ∧
      Circuit t D.u R d S v s y r (q.tick δ) xs archive D.sc A rs E (f.shift δ) (w.tick f.desk f.mark δ) z₀ ∧
      Plan t D.u R y r (f.shift δ).desk ∧ 0<δ ∧
      f.desk.timed (w.cap f.desk f.mark) D.sc=some δ ∧
      ¬Closed (f.shift δ).desk.s.g (f.shift δ).desk.shelf.M := by
  obtain ⟨b,e,j,win,hit,circuit,p⟩ := seekRun D h plan wide limit closed
  obtain ⟨y,k,rest⟩ := flowRun circuit p wide closed win hit
  exact ⟨e,y,(j.seq k).mono (pulseCost t D.positive _),win,rest⟩

#print axioms flowRun
#print axioms pulseCost
#print axioms pulseRun
end PortWorld
