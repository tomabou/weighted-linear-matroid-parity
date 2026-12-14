import PortEpochBandJoin
import BoardChronicleBandHot
import BoardChronicleCapTariff

namespace PortEpoch.Later.Selection
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart (Job addr Check)
open StencilPort (header)
open RollKernel (Recipe)
open PortChart.PriceBank (program)
open PortTracked (body)
open PortEpoch.Physical.Fixed (landing assembled nextAppend)
open PortEpoch.Physical.Recut (toll)
open PortStrips.Boot (allowance)
set_option maxRecDepth 7900

variable {K reject ret fuel deg extra : Nat}

/-- The true signed cap arm, accepted only as code at its actual numeric
fall-through, with the exact paid transition and unchanged defect. -/
def HotHandler (a : Recipe .rect (2*K) (4*K+1)) (reject ret fuel deg extra : Nat)
    (wide : 128≤header a.tab) : Prop :=
  let e := landing a program reject ret [] [] []
  let m := assembled a program e []
  ∀ (p₁ base : Program), ∃ hotCode : Nat→Program,
    let activate := Chill.activate a.tab
    let endPC := addr base
    let tx := addr (transaction a program reject ret m [] p₁ endPC)
    let q := quietAnchor a.tab activate base
    let h := q+(quietCode a.tab).size+2
    let qc := quietFork a.tab activate (quietCode a.tab) base (.le 87 10) hotCode
    let f := q+(qc q).length
    let start := headAt a.tab (cold a.tab activate base) tx f
    ∀ tail, SetDown hotCode (body a program reject ret m [] tail) h →
    ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
      [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
      (D : Job F P),
      BandHot a D.sc D.u program reject ret m [] tail p₁ endPC fuel deg extra start h wide

theorem quietFromHot {a : Recipe .rect (2*K) (4*K+1)} (wide : 128≤header a.tab)
    (room : quietThreshold a extra≤PortDispatchSteps.total a fuel)
    (impl : HotHandler a reject ret fuel deg extra wide) :
    QuietHandler a reject ret fuel deg extra wide (quietCode a.tab) (.le 87 10) := by
  intro p₁ base
  obtain ⟨hotCode,hot⟩:=impl p₁ base
  refine ⟨hotCode,?_⟩
  dsimp only
  intro tail fork hotSite F P _ _ _ _ _ _ _ _ _ _ D
  exact bandQuietAt a D wide room fork (hot tail hotSite F P D)

def closeExtra (a : Recipe .rect (2*K) (4*K+1)) := 5532+margin a.tab+(StencilPivotBuild.price a.tab+7000)

noncomputable def closeFuel (a : Recipe .rect (2*K) (4*K+1)) :=
  threshold a (closeExtra a)+allowance a+enough a.tab+toll a 5329+hotThreshold a (closeExtra a)

theorem capBudget (a : Recipe .rect (2*K) (4*K+1)) :
    hotThreshold a (closeExtra a)≤PortDispatchSteps.total a (closeFuel a) := by
  unfold closeFuel PortDispatchSteps.total
  omega

theorem targetHot (impl : ∀ k, 0<k → ∃ (a : Recipe .rect (2*k) (4*k+1))
    (reject ret : Nat) (wide : 128≤header a.tab),
    HotHandler a reject ret (closeFuel a) 0 (closeExtra a) wide) : FiveMachine.Goal := by
  apply nextAppend
  intro k hk
  obtain ⟨a,r,t,wide,hot⟩:=impl k hk
  have cap : enough a.tab≤PortDispatchSteps.total a (closeFuel a) := by
    unfold closeFuel PortDispatchSteps.total
    omega
  have radix : margin a.tab+(StencilPivotBuild.price a.tab+7000)≤closeExtra a := by
    unfold closeExtra
    omega
  have press : toll a 5329≤PortDispatchSteps.total a (closeFuel a) := by
    unfold closeFuel PortDispatchSteps.total
    omega
  have clock : quietThreshold a (closeExtra a)≤PortDispatchSteps.total a (closeFuel a) := by
    apply Nat.le_trans _ (capBudget a)
    unfold hotThreshold
    omega
  exact ⟨a,r,t,closeFuel a,0,closeExtra a,wide,
    by unfold closeFuel;omega,by unfold closeFuel;omega,Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
    appendFromBandClosure wide cap radix (closureFromQuiet wide press (quietFromHot wide clock hot))⟩

#print axioms targetHot
end PortEpoch.Later.Selection

