import BoardPageVent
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


namespace Rotor
variable (a : Rotor sc u s w routes k r disc)
  (c : Child w j k) (adm : w.stalk j∈routes k)
  (on : w.sets j x=true) (out : w.sets k y=true ∧ w.sets j y=false ∧ y≠w.stalk j)
  (hit : (w.wires s.desk).edge x y)
local notation "G" => (Ground u w k)
local notation "S" => (coeff s.desk.shelf.B)
local notation "ls" => (List.range (grand u))
local notation "U" => (2*j+1)
local notation "T" => (w.wires s.desk)



structure Vector (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P)
    (k i : Nat) (f : Nat→Int) : Prop where
  good : Good (List.range (grand u)) (coeff s.desk.shelf.B) (Ground u w k) f
  fee : Enc sc (H w i-Reopen.Gauge.start w k) (ParityRoute.code f (List.range (grand u)))

theorem Vector.packed (v : Vector sc u s w k i f) : Wheel.Packed S f := by
  intro l
  by_cases nz : f l=0
  · exact .inl nz
  exact .inr (.inl (v.good.used l nz).2.2)

include a
theorem vector (m : j∈w.cs) (mi : i∈routes j) : ∃ f,Vector sc u s w j i f := by
  obtain ⟨n,live,valid,price⟩ := (a.stock _ m).1.node
  have o := (live i).mpr mi
  have p := valid _ o
  refine ⟨n.tag i,⟨p.live,?_,p.small⟩,price _ o⟩
  intro l nz
  obtain ⟨q,axis,e⟩ := p.used _ nz
  exact ⟨⟨groundLine a.even axis,q⟩,axis,e⟩

theorem trace {l : Nat} {b : Bool} (v : Vector sc u s w k i f)
    (t : disc.wheel.Trace ls S G l b g)
    (fee : Enc sc (H w i-Reopen.Gauge.start w k) (ParityRoute.code g ls)) :
    disc.wheel.Trace ls S G l b f := by
  have eq : g=f := a.beam.chart.read (t.span a.beam.chart) v.packed t.silent
    (fun _ na=>v.good.zero na) fee v.fee rfl
  rw [←eq]
  exact t

include c adm
theorem totalInside (v : Vector sc u s w k (w.stalk j) f) :
    ∀d,Ground u w j d → f d=disc.wheel.total d := by
  obtain ⟨g,t,fee⟩ := a.backside c adm
  intro d grd
  exact (a.trace v t fee).internal rfl d (((a.beam.marked _ c).2.1 d).mpr grd)

include out
theorem outside (mi : y∈routes k) (v : Vector sc u s w k y g) :
    (∀d,Ground u w j d → g d=0) ∨ (∀d,Ground u w j d → g d=disc.wheel.total d) := by
  obtain ⟨l,b,z,face,t,fee⟩ := a.wheel.address _ (a.raw mi).1
  have ne : l≠2*j+1 := by
    intro eq
    rcases face with ⟨i,_,e,f⟩|⟨_,_,e,_⟩
    · have ij : i=j := by omega
      subst i
      exact f.elim (fun h=>Bool.false_ne_true (out.2.1.symm.trans h.2)) (fun h=>out.2.2 h.2)
    omega
  have q := a.trace v t fee
  rcases (a.regular c adm).views _ q.member ne b with zero|full
  · exact .inl (fun d p=>((q.agree ne).trans zero) d (((a.beam.marked _ c).2.1 d).mpr p))
  exact .inr (fun d p=>((q.agree ne).trans full) d (((a.beam.marked _ c).2.1 d).mpr p))

end Rotor
end Slice

#print axioms Slice.Rotor.outside
end PortChart.Exit
