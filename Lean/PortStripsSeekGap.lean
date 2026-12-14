import PortStripsSeek
import PortStripsFireGap

/-! Clone/stack gap invariant for the unmodified machine. -/
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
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


open PortRefresh (task)


open PortGauge.Trim.Yard (vault)
theorem InPark.split {i n : Nat} (p : InPark n R i) (hn : 0<n) :
    i<R+312*physical n ∨ R+560*physical n≤i := by
  have low := (PortGauge.Trim.Yard.facts hn).1
  rcases p with ⟨_,h⟩|⟨l,_⟩
  · exact .inl h
  unfold vault at l
  omega

theorem parkedStage (p : Plan t u R x r a) (wide : 128≤header t)
    (g : PortRefresh.Frame t u R x y) (h : PortRefresh.SeedFrame u.n R y z) (hn : 0<u.n) :
    Parked u.n R x z := by
  intro i site
  have geo := p.geo wide
  have lo := site.left hn
  have band := site.split hn
  exact ⟨(h.keep i (by unfold PortRefresh.protectedReg;omega)
      (by unfold PortRefresh.cold PortRefresh.clones;omega)).trans
    (g.keep i (by omega) (.inr (by unfold extent at geo;omega))
      (by unfold PortRefresh.queue;omega)),
    (congrFun h.val i).trans (g.vals i (by unfold PortRefresh.heap;omega))⟩

theorem seekRunGap (D : Job F P)
    (h : Circuit t D.u R d S v s x r q xs archive D.sc A rs E f w z₀)
    (plan : Plan t D.u R x r f.desk) (wide : 128≤header t)
    (limit : f.desk.shelf.axes.length≤4*(8*D.u.n))
    (closed : Closed f.desk.s.g f.desk.shelf.M) :
    ∃ y e, Runs D.sc D.u (seek t) x y
      (allowance t D.u.n (FiveScan.reads (task D.u.n f.desk none))) ∧
      (FiveScan.run (task D.u.n f.desk none)).winner=some e ∧
      Hit f.desk D.u.n e y ∧
      Circuit t D.u R d S v s y r q xs archive D.sc A rs E f w z₀ ∧
      Plan t D.u R y r f.desk ∧ Preserved D.u.n R x y ∧ Shadow D.u.n R x y ∧
      Parked D.u.n R x y := by
  obtain ⟨e,won⟩ := PortRefresh.forced h plan closed
  obtain ⟨a,p,o,idx,field,val,res⟩ := PortLanePrefixSeal.run (u:=D.u) (sc:=D.sc) (x:=x)
  have k : Link t D.u R x a := Link.make wide (fun i hi=>idx i (by omega)) val field res
  have pw := k.plan wide plan
  obtain ⟨b,trees,r₁,⟨c,m,l⟩,raw,circuit,panel⟩ :=
    PortRefresh.staged (k.circuit wide h) wide pw.words pw.prices none limit
  let prior := fromCircuit D circuit panel wide limit raw
  have gate : Padded prior b trees := formed D circuit panel wide limit raw
  obtain ⟨y,r₂,result,safe,keep,post⟩ := PortStrips.fireRunGap gate wide (paintKept pw wide m l o) (e:=e) won
  refine ⟨y,e,((p.seq r₁).seq r₂).mono (cost prior),won,result,
    safe.circuit wide circuit,safe.plan wide panel,?_,?_,?_⟩
  case refine_3 =>
    have start : Parked D.u.n R x a :=
      fun i h => ⟨idx i (by have := h.left D.positive;omega),congrFun val i⟩
    exact start.trans ((parkedStage pw wide m l D.positive).trans post)
  · intro i lo hi
    have pos := pw.geo wide
    have large : 128≤i := by unfold base at lo; omega
    have room : i<PortRefresh.cold D.u.n R := by unfold PortRefresh.cold;unfold output at hi;omega
    exact (safe.low i large room).trans ((l.keep i (by unfold PortRefresh.protectedReg;omega)
      (.inl room)).trans ((tracks pw wide m i lo hi).trans (idx i (by omega))))
  intro i lo hi
  exact (keep i lo hi).trans ((congrFun l.val i).trans ((scores m i lo hi).trans (congrFun val i)))


#print axioms InPark.split
#print axioms parkedStage
#print axioms seekRunGap

end PortStrips
