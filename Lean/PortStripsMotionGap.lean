import PortStripsMotion
import PortStripsSeekGap

/-! Clone/stack gap invariant for the unmodified machine. -/
namespace PortStrips
open PortWorld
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


theorem flowRunGap {e : Nat×Nat} (hn : 0<u.n)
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
      ¬Closed (f.shift δ).desk.s.g (f.shift δ).desk.shelf.M ∧ Preserved u.n R x y ∧ Shadow u.n R x y ∧ Parked u.n R x y := by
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
    landed.shift closed timed pos,p.bumped wide d prices,pos,timed,opened,?_,?_,?_⟩
  · rw [PortClockShift.pair,exactI _ (by decide),exactI _ (by decide)]
    exact hit.labels
  · unfold key
    rw [d.vals 10 (by decide) (.inl (by omega)), d.vals (10+1) (by decide) (.inl (by omega))]
    exact fee
  · intro i lo _
    exact exactI _ (by unfold base at lo;omega)
  · intro i lo hi
    exact (d.vals i (by omega) (by omega)).trans (g.keep i (by omega) (by omega))
  intro i slot
  have := slot.left hn
  exact ⟨exactI i (by omega),(d.vals i (by omega) (by omega)).trans (g.keep i (by omega) (by omega))⟩


theorem pulseRunGap (D : Job F P)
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
      ¬Closed (f.shift δ).desk.s.g (f.shift δ).desk.shelf.M ∧ Preserved D.u.n R x y ∧ Shadow D.u.n R x y ∧
      Parked D.u.n R x y := by
  obtain ⟨b,e,j,win,hit,circuit,p,p₁,p₂,p₃⟩ := PortStrips.seekRunGap D h plan wide limit closed
  obtain ⟨y,k,h1,h2,h3,h4,h5,h6,h7,h8,s₁,s₂,s₃⟩ := PortStrips.flowRunGap D.positive circuit p wide closed win hit
  exact ⟨e,y,(j.seq k).mono (pulseCost t D.positive _),win,h1,h2,h3,h4,h5,h6,h7,h8,
    fun i a b=>(s₁ i a b).trans (p₁ i a b),(fun i a b=>(s₂ i a b).trans (p₂ i a b)),p₃.trans s₃⟩



#print axioms flowRunGap
#print axioms pulseRunGap

end PortStrips
