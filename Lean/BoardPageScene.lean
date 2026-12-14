import BoardPageInlet
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open PortPivot ParityLayout ParityBridge PortChart.Street
open ParityPriceRead (Enc)
open PortController (grand)
open ForestLine (coeff)
open Slice (HasPage RealPages RealPaths ChildPaths)
open ParityRoute (small)
open ForestChain (Good)
namespace Slice
variable {r : Nat} {disc : Disc} {f g z : Nat→Int}



structure Scene (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P)
    (routes : Nat→List Nat) (k : Nat) (disc : Disc) : Prop where
  base : Station sc u s w
  vault : Vault sc u s.desk.shelf w
  even : u.m%2=0
  stock : Stack.Holds sc u s w routes
  beam : Bearings sc u s.desk.shelf.B w k disc
  quiet : Reopen.Gauge.Quiet u s.desk.shelf.B w k
  slot : k∈w.cs

theorem scene (h : Station sc u s w) (mk : k∈w.cs)
    (p : Folios sc u s w routes) (cab : Cabinet s w) (paid : w.paidAll)
    (even : u.m%2=0) (free : Free u s.desk s.mark) :
    ∃disc,Scene sc u s w routes k disc := by
  obtain ⟨disc,atK⟩ := p.indexed k mk
  have net := h.escrow
  refine ⟨disc,h,⟨h.armed.ready.table,net.layout,cab.top,paid,cab.kept,net.ff,net.due,
    net.ledger.dual,net.unique,net.own,net.real,net.loc.scope⟩,even,p.stored,atK.fact,?_,mk⟩
  intro i q
  have b := realBound even q.1
  have e : ParityCode.pair i∈graph u := PortLaunch.fullPair even (by omega)
  apply Bool.eq_false_iff.mpr
  intro yes
  have absent := h.ports.unmarked h.escrow.toNetwork (free _ e yes) mk
  exact Bool.false_ne_true (absent.symm.trans q.2)

namespace Scene
variable (a : Scene sc u s w routes k disc) (c : Child w j k)
  (d : Child w l k) (ne : j≠l) (xi : w.sets j x=true) (yi : w.sets l y=true)
  (xy : (w.wires s.desk).edge x y)
  {u₀ : Nat} (on : w.sets k u₀=true) (off : w.sets j u₀=false) (different : u₀≠w.stalk j)
  (xz : (w.wires s.desk).edge x u₀)
local notation "G" => (Ground u w k)
local notation "S" => (coeff s.desk.shelf.B)
local notation "ls" => (List.range (grand u))
local notation "U" => (2*j+1)
local notation "T" => (w.wires s.desk)
open Reopen.Gauge.Spine (depths)
open ParityProgressWitness (height)



include a
theorem docket : Docket w := Docket.vault a.vault
theorem cab : Cabinet s w := ⟨a.vault.top,a.vault.secure⟩
theorem wheel :
    disc.wheel.Registry ls S G sc (Heritage.Raw s.desk.shelf w routes k)
      (fun i=>H w i-Reopen.Gauge.start w k) (disc.at u w k) :=
  a.beam.registry a.vault a.slot a.even a.quiet (fun j c=>(a.stock j c.key).1)

theorem overlap (rx : Heritage.Raw s.desk.shelf w routes k x)
    (ry : Heritage.Raw s.desk.shelf w routes k y)
    (eq : H w x=H w y) (diff : x≠y) :
    Enc sc (H w x-Reopen.Gauge.start w k) (ParityRoute.code disc.wheel.total ls) := by
  have z := a.wheel
  obtain ⟨m,b,f,fx,tx,px⟩ := z.address _ rx
  obtain ⟨n,d,g,fy,ty,py⟩ := z.address _ ry
  have same : f=g := z.chart.read (tx.span z.chart) (ty.span z.chart) tx.silent ty.silent
    px py (by rw [eq])
  subst g
  have off : ¬(m=n ∧ b=d) := by
    rintro ⟨rfl,rfl⟩
    apply diff
    exact z.inject _ _ rx ry _ _ fx fy (by rw [eq])
  obtain ⟨o,e,start⟩ := z.chart.origin
  have full : f=disc.wheel.total := by
    by_cases x₁ : Wheel.Corner o e m b
    · by_cases y₁ : Wheel.Corner o e n d
      · exact False.elim (off ⟨x₁.1.trans y₁.1.symm,x₁.2.trans y₁.2.symm⟩)
      exact tx.extreme z.chart.rule start ty x₁ y₁
    by_cases y₁ : Wheel.Corner o e n d
    · exact ty.extreme z.chart.rule start tx y₁ x₁
    exact False.elim (off (tx.consistent z.chart.rule start ty x₁ y₁))
  rw [←full]
  exact px

end Scene
end Slice

#print axioms Slice.Scene.overlap
end PortChart.Exit
