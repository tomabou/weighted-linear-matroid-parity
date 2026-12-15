import BoardPositionDrop
import PortChartGaugeClock
/-! The same local frame transports both signed compass data and the
finite dormant-roster dictionary. Neither transfer needs an orientation
of the marked block or a uniquely selected positive cap. -/
namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ParityShieldPort ForestLine.Executable
open ForestLine (Touch)
open Heritage (Child)
open PortController (grand)
set_option maxHeartbeats 3100000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [IntModule P] [LE P]
  {sc : Scalars P} {u : Input F P} {s z : Frontline F P} {w v : Books P}
  {i j k t b d y r x : Nat} {g g' : Tray F} {δ : Lex P}
  {routes : Nat→List Nat} {c : Cutout}

theorem PositionFrame.settled (p : PositionFrame u g g' w v k)
    (a : Settled sc u g w routes k) : Settled sc u g' v routes k := by
  have site : place v k=place w k := by
    funext i
    unfold place
    rw [p.mask]
  obtain ⟨n,live,norm,price⟩ := a.1.node
  refine ⟨⟨fun i mi=>by rw [p.mask];exact a.1.inner i mi,a.1.occupied,?_⟩,?_⟩
  · rw [site,p.basis]
    refine ⟨n,live,norm,?_⟩
    intro i mi
    have inn : v.sets k i=true := by rw [p.mask];exact a.1.inner _ ((live _).mp mi)
    rw [p.delta _ inn]
    exact price _ mi
  intro i inn ex
  exact a.2 _ (p.mask ▸ inn) (p.exposed _ inn ex)

variable [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]


theorem PositionFrame.clock (base : Station sc u s w) (even : u.m%2=0)
    (cab : Cabinet s w) (mk : k∈w.cs) (δ : Lex P) :
    PositionFrame u s.desk.shelf (s.shift δ).desk.shelf w (w.tick s.desk s.mark δ) k := by
  let v := w.tick s.desk s.mark δ
  let net := base.escrow.toNetwork
  have d : Docket w := ⟨cab.top,base.escrow.unique,base.escrow.own,base.escrow.due⟩
  obtain ⟨b,tag⟩ := base.ports.cover k mk
  have fixP (i : Nat) (on : w.sets k i=true) : v.p i=w.p i := by
    have ne : i≠b := fun z=>Bool.false_ne_true
      (((net.marks _ _ tag).2.2 _ mk).symm.trans (z ▸ on))
    change w.p i+velocity s.desk s.mark δ i=_
    unfold velocity
    rw [←net.atKey mk on,tag]
    dsimp only
    rw [ite_eq_right ne,AddCommMonoid.add_zero]
  have kids (j : Nat) : Child v j k ↔ Child w j k := by
    constructor <;> intro p <;> exact ⟨p.key,p.ne,p.below,p.direct⟩
  refine ⟨rfl,rfl,kids,fun _ _=>rfl,fixP _ (d.both mk).1,
    fun j t=>fixP _ (childBudInside d mk ((kids j).mp t)),?_,?_,fun _ _ ex=>ex⟩
  · intro l p b
    apply fixP
    have n := realBound even p.1.1
    have pair : ParityCode.pair l∈graph u := PortLaunch.fullPair even (by omega)
    cases b
    · exact (base.escrow.real _ mk _ pair).symm.trans p.1.2
    exact p.1.2
  intro i on
  rw [←(DockClock (s:=s) d δ).fromTip mk,←d.fromTip mk]
  change _-H (w.tick s.desk s.mark δ) (tip w k)=_
  rw [Stack.innerHeight base.ports net mk tag on,
    Stack.innerHeight base.ports net mk tag (d.both mk).1]
  grind only

theorem signedClock (base : Station sc u s w) (even : u.m%2=0)
    (cab : Cabinet s w) (δ : Lex P) (prior : PositionedAll sc u s.desk.shelf w) :
    PositionedAll sc u (s.shift δ).desk.shelf (w.tick s.desk s.mark δ) := by
  intro k mk
  obtain ⟨z,p⟩ := prior k mk
  exact ⟨z,p.transport (PositionFrame.clock base even cab mk δ)⟩

#print axioms PositionFrame.settled
#print axioms PositionFrame.clock
#print axioms signedClock
end PortChart.Exit.Reopen.Gauge
