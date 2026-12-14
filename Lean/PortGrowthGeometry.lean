import PortGrowthReceipt
import PortChartGaugeRiseCode
/-! Consequences of the actual post-sweep inventory. In particular the
orientation comes from row membership rather than an assumed parity. -/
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
theorem Birth.shape (a : Birth t u R d S v s x y r q stock archive sc A rs E f w i j k routes) :
    (sweep (f.fuseAt i j (2*k) (2*k+1))).desk.shelf.Layout
      (w.folder f.desk (f.desk.indexedFork i j) (2*k) (2*k+1)).ds := by
  obtain ⟨_,h,_⟩:=a.out.trace
  rw [←a.ledger];exact h.phase.base.escrow.layout

theorem Birth.names (a : Birth t u R d S v s x y r q stock archive sc A rs E f w i j k routes) :
    (w.folder f.desk (f.desk.indexedFork i j) (2*k) (2*k+1)).cs=Desk.spare w.cs::w.cs := by
  obtain ⟨_,m⟩:=a.branch
  simp [Books.folder,m,Books.attach]

theorem Birth.short (a : Birth t u R d S v s x y r q stock archive sc A rs E f w i j k routes) :
    w.cs.length<physical u.n := by
  let g:=(sweep (f.fuseAt i j (2*k) (2*k+1))).desk.shelf
  have sub : g.axes⊆List.range (physical u.n):=fun _ l=>List.mem_range.mpr (a.plan.bound _ l)
  have lim : g.axes.length≤(List.range (physical u.n)).length:=ParityDefect.subset_bound a.plan.clear sub
  have d : g.D=((w.folder f.desk (f.desk.indexedFork i j) (2*k) (2*k+1)).ds).map Prod.fst:=a.shape.1
  rw [Shelf.axes,List.length_append,Shelf.rows,List.length_append,d,
    List.length_map,Books.ds,List.length_map,a.names,List.length_cons,List.length_range] at lim
  omega

theorem Birth.edges (a : Birth t u R d S v s x y r q stock archive sc A rs E f w i j k routes)
    {l : Nat} (m : l∈(w.folder f.desk (f.desk.indexedFork i j) (2*k) (2*k+1)).cs) :
    let z:=(w.folder f.desk (f.desk.indexedFork i j) (2*k) (2*k+1)).link l
    let g:=(sweep (f.fuseAt i j (2*k) (2*k+1))).desk.shelf
    z.1∈g.rows ∧ z.2∈g.cols := by
  dsimp only
  constructor
  · apply List.mem_append_right;rw [a.shape.1]
    exact List.mem_map_of_mem (List.mem_map_of_mem m)
  apply List.mem_append_right;rw [a.shape.2]
  exact List.mem_map_of_mem (List.mem_map_of_mem m)

theorem Birth.oldKeys (a : Birth t u R d S v s x y r q stock archive sc A rs E f w i j k routes) :
    ∀l∈w.cs,(w.link l).1<physical u.n := by
  intro l m
  have p:=a.edges (l:=l) (by rw [a.names];exact List.mem_cons_of_mem _ m)
  obtain ⟨r,st⟩:=a.branch
  have e : (w.folder f.desk (f.desk.indexedFork i j) (2*k) (2*k+1)).link l=w.link l:=by
    simp [Books.folder,st,Books.attach,Nat.ne_of_lt (Desk.spareGt m)]
  rw [e] at p
  exact a.plan.bound _ (List.mem_append_left _ p.1)

theorem Birth.link (a : Birth t u R d S v s x y r q stock archive sc A rs E f w i j k routes) :
    (w.folder f.desk (f.desk.indexedFork i j) (2*k) (2*k+1)).link (Desk.spare w.cs)=
      orient (PortClip.painted q f i j k r (2*k)) k := by
  have p:=a.edges (l:=Desk.spare w.cs) (by rw [a.names];exact List.mem_cons_self)
  obtain ⟨l,st⟩:=a.branch
  have e : (w.folder f.desk (f.desk.indexedFork i j) (2*k) (2*k+1)).link (Desk.spare w.cs)=
      joint f.desk (2*k) (2*k+1) l:=by simp [Books.folder,st,Books.attach]
  rw [e] at p ⊢
  have yes:=a.plan.sides.rows (2*k) (Nat.lt_of_succ_lt a.record.pair)
  by_cases h : l∈f.desk.shelf.rows
  · rw [joint,ite_eq_left h] at p ⊢
    exact (ite_eq_left (yes.mpr p.1)).symm
  rw [joint,ite_eq_right h] at p ⊢
  have no : ¬(PortClip.painted q f i j k r (2*k)).rows false=true:=fun m=>
    (List.nodup_append.mp a.plan.clear).2.2 _ (yes.mp m) _ p.2 rfl
  exact (ite_eq_right no).symm
#print axioms Birth.shape
#print axioms Birth.names
#print axioms Birth.short
#print axioms Birth.edges
#print axioms Birth.oldKeys
#print axioms Birth.link

end PortCue
