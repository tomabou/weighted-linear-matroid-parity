import BoardPageReal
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


/-- In each current cut, all but at most one direct child have
    their bud recorded as a route. The exception can be the erased mouth. -/
def Escorts (w : Books P) (routes : Nat→List Nat) :=
  ∀k∈w.cs,∀i l,Child w i k→Child w l k→i≠l→
    w.stalk i∈routes k ∨ w.stalk l∈routes k

namespace Escorts
theorem empty (none:w.cs=[]) : Escorts w routes := by
  intro k mk
  rw [none] at mk;contradiction

theorem shift (old:Escorts w routes) {z:Books P} {rs:Nat→List Nat}
    (cs:z.cs=w.cs) (eq:∀k∈w.cs,z.sets k=w.sets k)
    (buds:∀k∈w.cs,z.stalk k=w.stalk k)
    (same:∀k∈w.cs,rs k=routes k) : Escorts z rs := by
  intro k mk i l d e ne
  rw [cs] at mk
  have read (a b:Nat) (ma:a∈w.cs) (mb:b∈w.cs) :
      Below z.sets a b ↔ Below w.sets a b := by
    unfold Below
    simp only [eq _ ma,eq _ mb]
  have get {a} (x:Child z a k) : Child w a k := by
    have ma:=cs ▸ x.key
    refine ⟨ma,x.ne,(read _ _ ma mk).mp x.below,?_⟩
    intro b mb ab bk
    exact x.direct b (cs.symm ▸ mb) ((read _ _ ma mb).mpr ab) ((read _ _ mb mk).mpr bk)
  have di:=get d
  have el:=get e
  rw [buds i di.key,buds l el.key,same k mk]
  exact old k mk i l di el ne

end Escorts


#print axioms Escorts.shift
end PortChart.Exit
