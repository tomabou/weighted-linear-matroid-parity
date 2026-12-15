import PortChartPlan

/-! Shared placement: keep the original raw table and price bank intact. The auxiliary coefficient strip and logical-to-physical targets are disjoint from every subsequently written dense cell. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


structure Job (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] where
  sc : Scalars P
  u : Input F P
  x : Ctrl F P
  reserve : Nat
  header : Nat
  start : Resume sc u x
  legal : u.Legal
  even : u.m%2=0

namespace Job
variable (D : Job F P)

def d := record D.x
def N := 64*D.u.n
def E := PortPivot.floor D.u
def base := D.E+256+D.reserve+D.header+8+15*D.N
def coef := D.E+256
def bank := 16+D.N

theorem positive : 0<D.u.n := Nat.lt_of_lt_of_le D.legal.1 D.legal.2.1
theorem m : D.u.m ≤ D.u.n := D.legal.2.1
theorem dim : span D.u ≤ D.N := by
  have := D.m
  unfold span N
  omega
theorem cap : count D.u ≤ D.u.n := by have := D.m; have := bounds D.even;omega
theorem room : D.coef+2*count D.u ≤ D.base := by
  have := D.cap
  unfold base coef N
  omega
theorem sep : D.E+7 ≤ D.base := by unfold base;omega
theorem launch : D.u.n+D.u.m = 2*count D.u := (bounds D.even).symm
theorem long : 0 < D.N := by have := D.positive; unfold N;omega
theorem win : Winner D.u D.x D.d := D.start.first.optimal
theorem offer : Offer D.u D.d.line D.d.top D.d.mate := D.win.offer
theorem raw : Fill D.u D.x.field D.u.m 0 := D.start.start.mem.data
theorem stamped : Written D.sc D.u D.x (grand D.u) := D.start.start.prices

theorem blank {r : Nat} (h : D.E ≤ r) : D.x.field r=0 := by
  have pos : 0 < span D.u := by have := D.positive;unfold span;omega
  let q := r / span D.u
  let k := r % span D.u
  have eq : loc D.u q k = r := by
    unfold q k loc
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have le : D.u.m ≤ q := (Nat.le_div_iff_mul_le pos).mpr h
  rw [←eq,D.raw q k (Nat.mod_lt _ pos),ite_eq_right (by omega)]

theorem boundE : D.E ≤ D.N*D.N := Nat.mul_le_mul
  (by have := D.m; unfold N;omega) D.dim

theorem seed : D.x.index 0 = D.u.m ∧ D.x.index 1=D.u.g ∧ D.x.index 2=0 ∧
    D.x.index 4=count D.u ∧ D.x.index 6=D.E :=
  ⟨D.start.start.mem.frame.height,D.start.start.mem.frame.width,D.start.start.mem.frame.zero,
    D.start.start.mem.frame.count,D.start.start.mem.endPtr⟩

end Job

variable (D : Job F P)

structure MapRegs (D : Job F P) (x : Ctrl F P) : Prop where
  low : ∀ i < 37, x.index i=D.x.index i
  n : x.index 37=D.N
  base : x.index 38=D.base
  limit : x.index 39=D.base+D.N*D.N
  coef : x.index 40=D.coef
  logical : x.index 41=D.u.n
  real : x.index 42=2*count D.u
  span : x.index 43=PortController.span D.u
  startSlot : x.index 44=slot (count D.u)
  endSlot : x.index 45=slot (grand D.u)
  bank : x.index 46=D.bank
  first : x.index 47=root D.u D.d.top
  second : x.index 48=root D.u D.d.mate

theorem MapRegs.move {D : Job F P} (h : MapRegs D x) (e : ∀ i < 49, y.index i=x.index i) :
    MapRegs D y :=
  ⟨fun i hi => (e i (by omega)).trans (h.low _ hi),(e 37 (by decide)).trans h.n,
    (e 38 (by decide)).trans h.base,(e 39 (by decide)).trans h.limit,(e 40 (by decide)).trans h.coef,
    (e 41 (by decide)).trans h.logical,(e 42 (by decide)).trans h.real,(e 43 (by decide)).trans h.span,
    (e 44 (by decide)).trans h.startSlot,(e 45 (by decide)).trans h.endSlot,
    (e 46 (by decide)).trans h.bank,(e 47 (by decide)).trans h.first,(e 48 (by decide)).trans h.second⟩

theorem MapRegs.seed {D : Job F P} (h : MapRegs D x) :
    x.index 0=D.u.m ∧ x.index 1=D.u.g ∧ x.index 2=0 ∧ x.index 4=count D.u ∧ x.index 6=D.E :=
  ⟨(h.low 0 (by decide)).trans D.seed.1,(h.low 1 (by decide)).trans D.seed.2.1,
    (h.low 2 (by decide)).trans D.seed.2.2.1,(h.low 4 (by decide)).trans D.seed.2.2.2.1,
    (h.low 6 (by decide)).trans D.seed.2.2.2.2⟩


def Job.kind (D : Job F P) (j : Nat) :=
  if Live D.u j (gate D.u j) then (if X D.u j (gate D.u j)=0 then 2 else 1) else 0

structure PriceInput (D : Job F P) (x : Ctrl F P) : Prop where
  regs : MapRegs D x
  values : x.value=D.x.value
  lead : x.index 49=PortPivot.lead D.u D.d.line
  trail : x.index 50=PortPivot.trail D.u D.d.line
  gate : ∀ j < count D.u, x.index (D.coef+j)=PortPivot.gate D.u j
  kind : ∀ j < count D.u, x.index (D.coef+count D.u+j)=D.kind j

end PortChart

