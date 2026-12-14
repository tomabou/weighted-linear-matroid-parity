import PortChartSignedBirth
import PortChartGaugeSignedNameMap

namespace PortChart.Exit.Reopen.Gauge.Mixed
open Lean.Grind ParityCode ParityPrice ParityBud ParityBR ParityRoute ForestChain
  ParityShieldPort ParityConnectGate ParityPeelPass ParityLayout
  ForestLine.Executable PortChart.Street Heritage
open Spine (depths)
open PortController (grand)
open ForestLine (coeff)
open ParityPriceRead (Enc)
variable {F P : Type} [IntModule P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {k i j l x y m n r : Nat} {β d : Bool} {t b : Nat} {f : Cutout} {g : Tray F}
  {routes : Nat→List Nat} {B : List Nat} {c : Wheel}


variable {z : Disc} [LE P] {sc : Scalars P}
open ParityPriceRead (Enc)
open ParityRoute (code)
open PortChartRebase (Thin)

variable [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4500
open Spool

theorem bearings (base : Station sc u s w) (corr : Corresponds u s.desk)
    (fork : Fork base.armed.ready.live.family x y f)
    (fr : s.desk.shelf.Fresh (s.desk.tag f t b)) (stem : s.desk.s.before f=some r)
    (map : SignedNameMap u s (w.folder s.desk f t b) (Desk.spare w.cs) f)
    (p : Embark sc s.desk.s r f map.name (recipient s)
      (Ground u (w.folder s.desk f t b) (Desk.spare w.cs)) c) :
    let v := w.folder s.desk f t b
    let k := Desk.spare w.cs
    let Z : Disc := ⟨c,map.parity⟩
    Bearings sc u (s.desk.clip f t b).shelf.B v k Z ∧
      ∀D∈f.keys s.desk.s.g.block,Charge u v k Z sc (map.name D) (recipient s D) := by
  let v := w.folder s.desk f t b
  let k := Desk.spare w.cs
  let Z : Disc := ⟨c,map.parity⟩
  have raw : (s.desk.clip f t b).shelf.B=s.desk.shelf.B :=
    (ForestLine.Executable.Shelf.basis (s:=s.desk.shelf) (d:=s.desk.tag f t b)).1
  have paid (D : Nat) (m : D∈f.keys s.desk.s.g.block) :
      Charge u v k Z sc (map.name D) (recipient s D) := by
    unfold Charge
    rw [(feeAt base fork fr stem m).1,(initialTip base fork fr stem).1,←corr.labels]
    exact p.pay D m
  refine ⟨⟨?_,?_,?_,?_⟩,paid⟩
  · rw [raw,←corr.labels,←corr.sign]
    exact p.chart
  · rw [(initialTip base fork fr stem).1,←corr.labels]
    exact p.total
  · intro j m
    obtain ⟨D,a,n,g,b⟩ := map.marked _ m
    have eq : bud v j=recipient s D := by simp [recipient,g,v]
    rw [←n,eq]
    exact ⟨p.used _ a,fun i=>(p.slot D a i).trans (b i),paid _ a⟩
  · intro j m
    obtain ⟨D,a,n,e,g,b⟩ := map.plain _ m
    rw [←n]
    have eq : point j (!Z.parity j)=recipient s D := by
      rw [recipient,e]
      exact g.symm
    rw [eq]
    exact ⟨p.used _ a,fun i=>(p.slot D a i).trans (b i),paid _ a⟩

/-- A fold at a normal (non-source) root constructs a physical signature
for every exposed port, including any number of reversed old units. -/
theorem positionedBorn (base : Station sc u s w) (even : u.m%2=0) (cab : Cabinet s w)
    (corr : Corresponds u s.desk) (hit : s.desk.meet=some (x,y))
    (fork : Fork base.armed.ready.live.family x y f)
    (fr : s.desk.shelf.Fresh (s.desk.tag f t b)) (stem : s.desk.s.before f=some r) :
    ∃Z,Positioned sc u (s.desk.clip f t b).shelf (w.folder s.desk f t b) (Desk.spare w.cs) Z := by
  let v := w.folder s.desk f t b
  let k := Desk.spare w.cs
  let map := Names.signedBuild base even fork fr stem cab corr
  have live := base.armed.ready.live
  have account : Account s.desk.s (f.keys s.desk.s.g.block) (Ground u v k)
      map.name map.invert := ⟨map.back,scope base even corr fr stem⟩
  have bound : small s.desk.s.sign := by rw [corr.sign];exact smallCoeff _
  obtain ⟨z,p⟩ := embark live.book rfl rfl fork stem (live.found hit).2.1 bound account
    (recipient s) (fun _ m=>oriented base fork stem m)
  let Z : Disc := ⟨z,map.parity⟩
  obtain ⟨funded,paid⟩ := bearings base corr fork fr stem map p
  have raw : (s.desk.clip f t b).shelf.B=s.desk.shelf.B :=
    (ForestLine.Executable.Shelf.basis (s:=s.desk.shelf) (d:=s.desk.tag f t b)).1
  have dock := freshDocket base cab fork fr
  have top := (initialTip base fork fr stem).2
  have mk : k∈v.cs := bornLabel stem
  refine ⟨Z,funded,?_⟩
  intro i inn ex
  have keep := exposedAt base fork fr stem inn ex
  have m := keep.2.1
  have use := p.used _ m
  have fee := paid _ m
  have level := feeAt base fork fr stem m
  by_cases e : i=recipient s (s.desk.s.g.block i)
  · have ne : i≠s.desk.s.mouth f :=
      keep.2.2.resolve_left (by rw [stem];simp)
    have safe : z.Simple (Ground u v k) (coeff (s.desk.clip f t b).shelf.B)
        (map.name (s.desk.s.g.block i)) := by
      rw [raw,←corr.sign]
      exact p.free _ m (fun h=>ne (e.trans h))
    obtain ⟨g,q,tag⟩ := funded.back dock mk use fee (level.2.trans top.symm)
    rw [←e] at tag
    exact ⟨_,_,_,q,fun _=>safe,tag⟩
  obtain ⟨g,ok,price⟩ := positive base fork stem m keep.1 rfl e
  have axis := base.armed.ready.live.bound _ keep.1
  have cost : H v i=s.desk.s.g.h i :=
    (Stack.oldHeight w fr axis).trans (base.escrow.ledger.prices _ keep.1).symm
  have reg := funded.inward (x:=i) (f:=g) dock mk use fee (by
    rw [raw,←corr.labels,←corr.sign]
    exact p.adapt _ m _ ok) (by
    rw [cost,top,level.1,AddCommMonoid.add_zero,←corr.labels]
    exact price)
  obtain ⟨f,q,tag⟩ := reg
  exact ⟨_,_,_,q,by simp,tag⟩

#print axioms bearings
#print axioms positionedBorn
end PortChart.Exit.Reopen.Gauge.Mixed
