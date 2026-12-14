import PortChartRegistry
import PortChartGaugeReentry

namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ParityBud ParityBR ParityRoute ForestChain
  ParityShieldPort ParityConnectGate ParityPeelPass ParityLayout
  ForestLine.Executable PortChart.Street Heritage
open Spine (depths)
open PortController (grand)
open ForestLine (coeff)
open ParityPriceRead (Enc)
variable {F P : Type} [IntModule P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {h : Harvest F P}
  {k i j l x y m n r : Nat} {b d : Bool} {g : Tray F}
  {routes : Nat→List Nat} {B : List Nat} {c : Wheel}


variable {z : Disc} [LE P] {sc : Scalars P}
open ParityPriceRead (Enc)
open ParityRoute (code)
open PortChartRebase (Thin)

variable [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] [DecidableEq P] in
theorem removed (book : Vault sc u g w) (pivot : Pivot g w k r)
    (sub : ∀ j,Child w j k → Settled sc u g w routes j) : Heritage.Raw g w routes k r := by
  refine ⟨book.scope _ pivot.key _ pivot.inside,pivot.inside,?_,?_⟩
  · rintro rfl
    exact noDiag book _ pivot.hit
  intro j member inside
  refine (sub j member).2 _ inside ⟨tip w k,?_,pivot.hit.symm⟩
  apply Bool.eq_false_iff.mpr
  intro atJ
  rcases cabin_iff.mp atJ with yes|no
  · exact member.proper book pivot ((Docket.vault book).below pivot.key member.key yes)
  exact separate book pivot.key member.key no

theorem Bearings.selected (v : Bearings sc u g.B w k z)
    (book : Vault sc u g w) (pivot : Pivot g w k r) (even : u.m%2=0) (idle : Quiet u g.B w k)
    (sub : ∀ j,Child w j k → Settled sc u g w routes j)
    (real : ∃ i,i∈ends (graph u) ∧ w.sets k i=true)
    (pick : ∀ i,i∈routes k ↔ Eligible g w routes k r i) :
    Local sc u g.B w routes k ∧ ∀ i∈routes k,Admits sc u g.B w k z i := by
  have dir := v.registry book pivot.key even idle (fun _ c=>(sub _ c).1)
  have pay : Enc sc (H w r-start w k) (code z.wheel.total (List.range (grand u))) := by
    rw [(Docket.vault book).full pivot]
    exact v.total
  have donor := removed book pivot sub
  have active (i : Nat) (mi : i∈routes k) : Heritage.Raw g w routes k i ∧ i≠r :=
    (eligibleRaw r).mp ((pick i).mp mi)
  refine ⟨Local.ofSignatures (fun i mi=>(active i mi).1.2.1)
    (Heritage.occupied book pivot.key sub real pick) ?_ ?_,?_⟩
  · intro i mi j mj equal
    apply dir.distinct donor pay (active i mi).1 (active i mi).2
      (active j mj).1 (active j mj).2
    change (H w i).aux-(start w k).aux=(H w j).aux-(start w k).aux
    rw [equal]
  · intro i mi
    obtain ⟨f,fit,p⟩ := (dir.all donor pay (active i mi).1 (active i mi).2).2
    exact ⟨f,fit.weaken (fun _ t=>t.2),p⟩
  exact fun i mi=>(dir.all donor pay (active i mi).1 (active i mi).2).1

theorem quietAfter (a : h.Sound sc u s w) (m : k∈h.board.cs) :
    Quiet u h.board.B' (reserve h.board) k := by
  intro l inner
  have even := a.phase.even
  have n := realBound even inner.1
  have p : ParityCode.pair l∈graph u := PortLaunch.fullPair even (by omega)
  exact (a.interiorPair m p (maskLive _ inner.2).2).2.2

theorem chartWords (a : h.Sound sc u s w) (busy : h.Busy u)
    (fresh : ∀k∈h.board.new,∃z,Bearings sc u h.board.B' (reserve h.board) k z) :
    NewWords sc u h routes := by
  intro g k ks r m reach v _ pivot children spec
  have same : g.B=h.board.B' := by
    obtain ⟨xs,_,rfl⟩ := reach
    exact (tour a.vault (selector h) xs).realB
  obtain ⟨z,p⟩ := fresh k m
  have quiet := quietAfter a (a.visitedFee m).1
  rw [←same] at p quiet ⊢
  exact (p.selected v pivot a.phase.even quiet children (inZone a busy m) spec).1.node

#print axioms removed
#print axioms Bearings.selected
#print axioms quietAfter
#print axioms chartWords
end PortChart.Exit.Reopen.Gauge
