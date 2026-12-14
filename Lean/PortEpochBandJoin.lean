import PortEpochBandClose
import PortEpochBandAt
import PortEpochBandOpening
import PortEpochSelectEmit

/-! After fixed activation and genuine ordinary fusion are installed, the
only remaining executable callback is the cap-aware quiet arm (which
includes the forced release). Its code is already part of the fixed body. -/
namespace PortEpoch.Later.Selection
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart (Cmd Check Job addr)
open StencilPort (header)
open RollKernel (Recipe)
open TensorBlocks (Table)
open PortChart.PriceBank (program)
open PortTracked (body)
open PortEpoch.Physical.Fixed (landing assembled AppendDeep)
open PortEpoch.Physical.Recut (toll)
set_option maxRecDepth 7900

variable {K reject ret fuel deg extra : Nat} {a : Recipe .rect (2*K) (4*K+1)}

def ordinaryCode (a : Recipe .rect (2*K) (4*K+1)) (base : Program) (pc : Nat) : Program :=
  (signedPress a).emit pc ++
    [.jump (whereStart a.tab (PortReplayAt.place (Chill.activate a.tab) base 0))]

def QuietHandler (a : Recipe .rect (2*K) (4*K+1)) (reject ret fuel deg extra : Nat)
    (wide : 128≤header a.tab) (cmd : Cmd) (check : Check) : Prop :=
  let e := landing a program reject ret [] [] []
  let m := assembled a program e []
  ∀ (p₁ base : Program), ∃ hotCode : Nat→Program,
    let activate := Chill.activate a.tab
    let endPC := addr base
    let tx := addr (transaction a program reject ret m [] p₁ endPC)
    let q := quietAnchor a.tab activate base
    let h := q+cmd.size+2
    let quietCode := quietFork a.tab activate cmd base check hotCode
    let f := q+(quietCode q).length
    let start := headAt a.tab (cold a.tab activate base) tx f
    let pre := fragment a.tab (cold a.tab activate base) tx q f
    ∀ tail,
      Forked (body a program reject ret m [] tail) pre cmd check (addr start) h →
      SetDown hotCode (body a program reject ret m [] tail) h →
      ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
        [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
        (D : Job F P),
        BandQuiet a D.sc D.u program reject ret m [] tail p₁ endPC fuel deg extra start (addr pre) wide

theorem closureFromQuiet (wide : 128≤header a.tab)
    (press : toll a 5329≤PortDispatchSteps.total a fuel)
    {cmd : Cmd} {check : Check} (quiet : QuietHandler a reject ret fuel deg extra wide cmd check) :
    BandClosure a reject ret fuel deg extra wide cmd check := by
  intro p₁ base _
  obtain ⟨hotCode,clock⟩ := quiet p₁ base
  refine ⟨Chill.activate a.tab,hotCode,ordinaryCode a base,?_⟩
  dsimp only
  intro tail _ coldSite forkSite _ _ hotSite fuseSite F P _ _ _ _ _ _ _ _ _ _ D
  let e := landing a program reject ret [] [] []
  let middle := assembled a program e []
  let tx := addr (transaction a program reject ret middle [] p₁ (addr base))
  let activate := Chill.activate a.tab
  let q := quietAnchor a.tab activate base
  let f := q+(quietFork a.tab activate cmd base check hotCode q).length
  let start := headAt a.tab (cold a.tab activate base) tx f
  have dest : addr start=whereStart a.tab (PortReplayAt.place activate base 0) := coldPC _ _ _ _ _
  have exactFuse : SetDown (fun p => (signedPress a).emit p ++ [Inst.jump (addr start)])
      (body a program reject ret middle [] tail) f := by
    rw [dest]
    exact fuseSite
  obtain ⟨pre,pc,fusion⟩ := SetDown.installed exactFuse
  refine ⟨?_,clock tail forkSite hotSite F P D,?_⟩
  · intro x y c storage cargo restocked pc busy carried
    exact Chill.bandOpening D.legal wide coldSite c cargo restocked pc busy carried
  change BandBirth a D.sc D.u program reject ret middle [] tail p₁ (addr base) fuel deg extra start f wide
  rw [pc]
  exact bandBirthAt a D.legal wide press fusion

#print axioms closureFromQuiet
end PortEpoch.Later.Selection

