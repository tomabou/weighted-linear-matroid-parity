import PortEpochBandFuture
import PortEpochSelectSetDown
import PortEpochAppendTarget

namespace PortEpoch.Later.Selection
open ParityCode
open PortChart (Cmd Check addr)
open StencilPort (header)
open RollKernel (Recipe)
open PortChart.PriceBank (program)
open PortTracked (body)
open PortEpoch.Physical.Fixed (landing assembled Wired AppendDeep)
set_option maxRecDepth 7800

variable {K reject ret fuel deg extra : Nat} {a : Recipe .rect (2*K) (4*K+1)}

/-- Cap code and genuine-fuse code must each be provided as input-independent
code emitters. Their numerical anchors, and their invariant's exact program,
are computed once. -/
def BandClosure (a : Recipe .rect (2*K) (4*K+1)) (reject ret fuel deg extra : Nat)
    (wide : 128≤header a.tab) (cmd : Cmd) (check : Check) : Prop :=
  let e := landing a program reject ret [] [] []
  let m := assembled a program e []
  ∀ (p₁ base : Program),
    (∀ after : Program, ∃ (tail p₀ more : Program),
      PortEpoch.Census.Together a program reject ret m [] tail false p₀ more (addr base) ∧
      PortEpoch.Census.Together a program reject ret m [] tail true p₁ after (addr base) ∧
      Wired a program reject ret e [] [] tail p₀ (addr base) ∧
      body a program reject ret m [] tail=base++after) →
    ∃ (activate : Cmd) (hotCode fuseCode : Nat→Program),
    let endPC := addr base
    let tx := addr (transaction a program reject ret m [] p₁ endPC)
    let q := quietAnchor a.tab activate base
    let h := q+cmd.size+2
    let quietCode := quietFork a.tab activate cmd base check hotCode
    let f := q+(quietCode q).length
    let start := headAt a.tab (cold a.tab activate base) tx f
    let pre := fragment a.tab (cold a.tab activate base) tx q f
    ∀ tail,
      body a program reject ret m [] tail=layout a.tab activate base tx quietCode fuseCode →
      PortReplayAt.Installed (body a program reject ret m [] tail) activate base (addr start) →
      Forked (body a program reject ret m [] tail) pre cmd check (addr start) h →
      addr (switch pre cmd check (addr start) h)=h →
      addr (switch pre cmd check (addr start) h ++ hotCode h)=f →
      SetDown hotCode (body a program reject ret m [] tail) h →
      SetDown fuseCode (body a program reject ret m [] tail) f →
      BandArms a program reject ret m [] tail p₁ start endPC fuel deg extra (addr pre) f wide

theorem appendFromBandClosure (wide : 128≤header a.tab)
    (cap : enough a.tab≤PortDispatchSteps.total a fuel)
    (bound : margin a.tab+(StencilPivotBuild.price a.tab+7000)≤extra)
    {cmd : Cmd} {check : Check} (close : BandClosure a reject ret fuel deg extra wide cmd check) :
    AppendDeep a reject ret fuel deg extra := by
  intro p₁ base layoutAt
  let e := landing a program reject ret [] [] []
  let m := assembled a program e []
  obtain ⟨activate,hotCode,fuseCode,deliver⟩ := close p₁ base layoutAt
  let tx := addr (transaction a program reject ret m [] p₁ (addr base))
  let qc := quietFork a.tab activate cmd base check hotCode
  obtain ⟨after,h⟩ := splitLayout a.tab activate base tx qc fuseCode
  refine ⟨after,?_⟩
  intro tail _ whole
  have ok := whole.trans h.symm
  obtain ⟨coldAt,selectAt,quietAt,hotPC,fusePC⟩ := forkFromLayout hotCode fuseCode ok
  obtain ⟨onHot,onFuse⟩ := downstream hotCode fuseCode ok
  exact selectAt.bandFuture wide cap bound (deliver tail ok coldAt quietAt hotPC fusePC onHot onFuse)

#print axioms appendFromBandClosure
end PortEpoch.Later.Selection

