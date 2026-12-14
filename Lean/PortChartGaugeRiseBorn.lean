import PortChartGaugeRiseShift
import PortGrowthGeometry
/-! Direct use of the actual paid press. Freeness is a consequence of post-sweep row and column nonduplication, not an extra caller assertion. -/
namespace PortCue
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open ForestLine.Executable
open PortChart (Cmd Runs)
open PortChart.Exit (Books Station)
open PortChart.Exit.Sweeper hiding run
open PortChart.Exit.Sweeper.Driver (price)
open PortClip (Circuit Encounter pending noted released issued action)
open PortBill (physical lines cost)
open PortPrefix (Book Certified Extends diff spent size)
open PortPulse (Archive)
open PortPulseRetire (retired)
open PortTracked (front back)
open PortNativePC (beginAt)
open PortPivot (Bid)
open PortRoster (Roster)
open PortChart (Labels)
open RollKernel (Recipe)
open StencilPort (header)
open TensorBlocks (Table)
open BoardCalendar (Log History)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5200000
set_option maxRecDepth 7200

variable {F P L : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {t : Table} {f : Frontline F P} {w : Books P}
  {s : FiveStore.Store F} {v : Book F P} {archive : Archive} {q : Log F P}
  {A : L→Nat→F} {rs : List L} {E stock : List Nat} {r : PortRoster.Roster} {d : Bid} {S : Labels}
  {K i j R c deg : Nat} {x : Ctrl F P}
open PortGrowth (Filed Shift Steady)
open PortSeat (Locator Locked freshMask)
open PortGauge.Trim.Yard.Files.Repair (Registry Bounded)
open PortGauge.Trim.Yard (vault)
open PortChart.Exit.Reopen.Gauge.Stack (extend)
variable {k δ : Nat} {routes : Nat→List Nat} {y z : Ctrl F P}

open PortGauge.Trim.Yard.Files.Repair.Rise (orient)
open PortChart.Exit (joint)

open PortGauge.Trim.Yard.Files (Home)
open PortGauge.Trim.Yard.Files.Repair (Mirror Ready Safe)
open PortGauge.Trim.Yard.Files.Repair.Rise

variable {addr old : Nat→Nat}


theorem Birth.added (a : Birth t u R d S v s x y r q stock archive sc A rs E f w i j k routes) :
    Added w (w.folder f.desk (f.desk.indexedFork i j) (2*k) (2*k+1)) (fresh w) ∧
    (w.folder f.desk (f.desk.indexedFork i j) (2*k) (2*k+1)).q (fresh w)=0 := by
  obtain ⟨p,h⟩:=a.branch
  have free : Desk.spare w.cs∉w.cs:=fun e=>Nat.lt_irrefl _ (Desk.spareGt e)
  refine ⟨⟨a.names,free,?_⟩,?_⟩
  · intro l m
    simp only [Books.folder,h]
    exact Books.atOld free m
  simp [Books.folder,h,Books.attach,PortChart.Exit.credit,fresh]

theorem Birth.unoccupied (a : Birth t u R d S v s x y r q stock archive sc A rs E f w i j k routes) :
    ∀l∈w.cs,(w.link l).1≠2*k ∧ (w.link l).1≠2*k+1 := by
  let b:=w.folder f.desk (f.desk.indexedFork i j) (2*k) (2*k+1)
  intro l m
  rw [←(a.added.1.old l m).1]
  have p:=a.edges (l:=l) (by rw [a.names];exact List.mem_cons_of_mem _ m)
  have p':=a.edges (l:=Desk.spare w.cs) (by rw [a.names];exact List.mem_cons_self)
  have s : (b.link l).1≠(b.link (Desk.spare w.cs)).2:=
    (List.nodup_append.mp a.plan.clear).2.2 _ p.1 _ p'.2
  have nd:=(List.nodup_append.mp (List.nodup_append.mp a.plan.clear).1).2.1
  rw [a.shape.1,ParityLayout.dr,Books.ds,a.names,List.map_cons,List.map_cons,List.nodup_cons] at nd
  have q' : (b.link l).1≠(b.link (Desk.spare w.cs)).1:=by
    intro he
    exact nd.1 (he ▸ (show (b.link l).1∈(w.cs.map b.link).map Prod.fst from
      List.mem_map_of_mem (List.mem_map_of_mem m)))
  unfold b at s q'
  rw [a.link,orient] at s q'
  split at s <;> rename_i hh
  · rw [ite_eq_left hh] at q'
    exact ⟨q',s⟩
  rw [ite_eq_right hh] at q'
  exact ⟨s,q'⟩

theorem Birth.issueReady (a : Birth t u R d S v s x y r q stock archive sc A rs E f w i j k routes)
    (reg : Registry x (physical u.n) R (vault u.n R) w.cs.length)
    (h : Home x u.n R (vault u.n R) w addr old)
    (mirror : Mirror x (physical u.n) (PortRole.bank u.n R) (vault u.n R) f.mark)
    (sl : Slotted u.n w addr)
    (st : x.index (R+55*physical u.n)=2*k) :
    ∃z,Runs sc u (cmd t) y z (4000*physical u.n) ∧
      Safe y z R (vault u.n R) (physical u.n) ∧
      Ready t u R z s (PortClip.painted q f i j k r) (w.fuse f i j (2*k) (2*k+1))
        (sweep (f.fuseAt i j (2*k) (2*k+1))).desk
        (sweep (f.fuseAt i j (2*k) (2*k+1))).mark
        (nextSlot u.n k w addr) (history w old) ∧
      Slotted u.n (w.fuse f i j (2*k) (2*k+1)) (nextSlot u.n k w addr) := by
  have free:=sl.unused a.record.pair a.unoccupied
  obtain ⟨r₁,h₁,m₁⟩:=shifted a.moved a.record.pair reg h mirror free
  obtain ⟨z,rz,sz,dz⟩:=appendRun sc a.plan a.live a.tagged r₁ h₁ m₁
    a.record.locator a.record.pair (a.stowed st) a.link a.short a.added.2
    a.record.masks a.added.1 free a.oldKeys (fun l _=>a.mirror l)
  rw [a.ledger]
  refine ⟨z,rz,sz,dz,sl.next a.added.1 ?_⟩
  unfold fresh
  rw [a.link,orient]
  split <;>simp

#print axioms Birth.issueReady
#print axioms Birth.added
#print axioms Birth.unoccupied
end PortCue

