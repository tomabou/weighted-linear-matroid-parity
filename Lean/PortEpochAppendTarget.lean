import PortEpochTwinAppend
import PortEpochDeepTarget

/-! The original runtime claim from a single handler on the second pivot's
actual fall-through. Build that handler against the chosen base and resume,
then use the same pinned body for the first and second pivot trajectories. -/
namespace PortEpoch.Physical.Fixed
open ParityCode
open PortChart (addr)
open PortChart.PriceBank (program uniform)
open RollKernel (Recipe)
open StencilPort (header)
open PortEpoch (threshold)
open PortStrips.Boot (allowance)
open PortTracked (body)

def AppendDeep {K : Nat} (a : Recipe .rect (2*K) (4*K+1)) (reject ret : Nat)
    (fuel deg extra : Nat) : Prop :=
  let e := landing a program reject ret [] [] []
  let m := assembled a program e []
  ∀ (p₁ base : Program),
    (∀ after : Program, ∃ (tail p₀ more : Program),
      Census.Together a program reject ret m [] tail false p₀ more (addr base) ∧
      Census.Together a program reject ret m [] tail true p₁ after (addr base) ∧
      Wired a program reject ret e [] [] tail p₀ (addr base) ∧
      body a program reject ret m [] tail=base++after) →
    ∃ after : Program,
      ∀ (tail : Program),
        Census.Together a program reject ret m [] tail true p₁ after (addr base) →
        body a program reject ret m [] tail=base++after →
        FutureDeep a program reject ret m [] tail fuel deg extra p₁ (addr base)

theorem nextAppend (impl : ∀ k, 0<k → ∃ (a : Recipe .rect (2*k) (4*k+1))
    (reject ret fuel deg extra : Nat),
    128≤header a.tab ∧ threshold a extra≤fuel ∧ allowance a≤fuel ∧ 5532≤extra ∧
    AppendDeep a reject ret fuel deg extra) : FiveMachine.Goal := by
  intro k hk
  obtain ⟨a,r,t,c,d,X,wide,cap,first,extra,localRun⟩ := impl k hk
  obtain ⟨p₁,base,installed⟩ := twinsAppend a program r t
  obtain ⟨after,handler⟩ := localRun p₁ base installed
  obtain ⟨tail,p₀,more,q,v,wire,whole⟩ := installed after
  obtain ⟨A,pos,solved⟩ := precisionDeep wide hk uniform cap q v rfl first extra wire
    (handler tail v whole)
  exact ⟨_,A,pos,fun F P _ _ _ _ _ _ _ _ _ _ sc u legal _ => solved F P sc u legal⟩

#print axioms nextAppend
end PortEpoch.Physical.Fixed
