import WordAfterCutBill
import WordGaugeOutputPlot
namespace WordRAM.Native.Pane.AfterCut.Roll
open WordRAM.Native.Flow
set_option maxRecDepth 9200
set_option maxHeartbeats 850000

theorem dry (T:TensorBlocks.Table) (pc:Nat):Dry (program T pc):=by
  unfold program
  exact (Dry.weave _ _).cat ((Dry.place _ _ _).cat
    (Dry.cat (byScan rfl) (Dry.cat (byScan rfl) (byScan rfl))))

theorem staticWidth (T:TensorBlocks.Table):length T=119:=by rfl

theorem static (T:TensorBlocks.Table) (pc:Nat):(program T pc).length=119:=
  (programLen _ _).trans (staticWidth _)

#print axioms dry
#print axioms static
end WordRAM.Native.Pane.AfterCut.Roll
