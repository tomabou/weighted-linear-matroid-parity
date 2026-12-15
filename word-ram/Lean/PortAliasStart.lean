import PortAliasBearing
import PortChartRestartReady
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Relabel the actual free reentry frame and discharge all signed
restart obligations. This renaming is local to one exposure. -/
namespace PortChart.Exit.Compact
open Lean.Grind ParityCode ParityLayout ParityBud ForestLine.Executable
open PortController (fullLabels span)
open SinglePortStart
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {F P : Type} {n i j k : Nat} {g : ForestLine.Executable.Shelf F} {w : Books P}

open Reopen
variable {a b : Alias} {x y l : Nat} {L K : List Nat}

open ParityPrice (Lex)
open PortController (grand totalColumns)
open ParityPivotDual (col)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

variable {u : Input F P} {sc : Scalars P} {s : Frontline F P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {origin : Lex P}
  {h₀ : Harvest F P} {e : Nat×Nat}


open Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
open ForestLine (Touch)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

theorem double (a b : Alias) (h : Double g w) : Double (chart a g) (ledger a b w) := by
  intro i mi j hit edge
  obtain ⟨k,mk,rfl⟩:=List.mem_map.mp mi
  change Touch (chart a g).M (bud (ledger a b w) (b.put k)) j at edge
  rw [bud_eq _ _ mk] at edge
  change j=tip (ledger a b w) (b.put k)
  rw [tip_eq _ _ mk]
  simp only [ledger,b.decode] at hit
  simp only [Touch,chart,matrix,a.decode] at edge
  exact (a.encode _).symm.trans (congrArg _ (h _ mk _ hit edge))

def front (u : Input F P) (a b : Alias) (g : ForestLine.Executable.Shelf F) (w : Books P)
    (origin : Lex P) (routes : Nat→List Nat) :=
  Reopen.stage u (chart a g) (ledger a b w) origin (paths a b routes)

structure Ready (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P)
    (routes : Nat→List Nat) : Prop where
  present : Harvest.Present sc u s w
  direct : RestartReady sc u s w routes
  folios : Folios sc u s w routes
  both : Double s.desk.shelf w
  force : Vault sc u s.desk.shelf w

theorem Fixed.ready (p : Fixed u a) (ev : u.m%2=0) (b : Alias)
    (v : Vault sc u g w) (seed : Residual sc u g w origin)
    (tight : Double g w) (pos : PositionedAll sc u g w)
    (paid : ∀k∈w.cs,Settled sc u g w routes k) :
    Ready sc u (front u a b g w origin routes) (ledger a b w) (paths a b routes) := by
  have d := p.vault b v
  have all := p.allSettled ev b paid
  have stations := Reopen.restart d ev (p.residual b seed) (dormant d all)
  have positions := p.positioned ev b pos
  have both := double a b tight
  refine ⟨⟨stations.1,stations.2.1,ev⟩,?_,⟨Corresponds.restart _ _ _,positions,all⟩,both,d⟩
  refine ⟨⟨stations.1,stations.2.1,⟨⟨d.top,d.secure⟩,Double.reserve both,?_,?_⟩⟩,
    stations.2.2.1,stageClear,⟨rfl,rfl,fun _ _=>rfl⟩,fun k mk _ _ _=>all k mk,
    stageWordReserve _,positions,all,d.strict⟩
  · intro i _
    exact Std.le_refl _
  intro k mk _ _ _ _
  exact d.strict k mk

def next (u : Input F P) (h : Harvest F P) (routes : Nat→List Nat) :=
  let w := reserve h.board
  front u (axis (span u) w) (cut w) (post h routes) w h.front.desk.s.origin (nextRoutes h routes)

def accounts (n : Nat) (w : Books P) := ledger (axis n w) (cut w) w

def routed (n : Nat) (h : Harvest F P) (routes : Nat→List Nat) :=
  paths (axis n (reserve h.board)) (cut (reserve h.board)) (nextRoutes h routes)

theorem ready (r : h₀.Restart sc u routes) :
    Ready sc u (next u h₀ routes) (accounts (span u) (reserve h₀.board)) (routed (span u) h₀ routes) := by
  have p := Indexed.station r.present.base r.present.even
  exact (p.fixedReal r.present.even).ready r.present.even _ r.tour.vault
    (r.tour.seed _ r.contact.residual) r.both r.folios.indexed r.folios.stored

#print axioms Fixed.ready
#print axioms ready
end PortChart.Exit.Compact
