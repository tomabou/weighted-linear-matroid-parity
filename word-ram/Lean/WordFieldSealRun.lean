import WordFieldSealPane
/-! Physical ABI for the two-word archive. -/
namespace WordRAM.FieldCPU.Seal
open Lean.Grind StencilCode
open RollCode (Tape setI)
open PortBill (physical)
open ParityPriceDigits (count)
open StencilPort (header)
open StencilStartup (directory)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {X Y Z : Tape F} {d p n k m N i j D a : Nat} {T : TensorBlocks.Table}
  {u : ParityCode.Input F P}

open Native.Pane (Directory)
open WordRelative.Source (boot Good seed)
open ParityCode (Scalars Ctrl)
open Ordinary (Codec)
open Native (Code File)
open StencilRelink (Buffer)
open RollCode (pack)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f ret : Nat} {sc : Scalars P} {z : Ctrl F P} {s : ForestLine.Executable.Frontline F P}
  {front back : List Code} {K : FiveStore.Store F} {w : Nat}


theorem bootPhysical (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (ok : Good T sc u (boot T sc u))
    (a : PortController.Written sc u z (PortController.grand u))
    (win : PortPivot.Winner u z (PortPivot.record z))
    (launch : Gauss.Result T u z b n (seed ok).x.line X)
    (pre : Start (link front (save T) ret back) u (pack z X front.length) n)
    (retAt : ret≤n)
    (space : Small b (n+fee u.n)) :
    ∃ Y j, Native.Run C (env C u weights) (link front (save T) ret back)
       (state C H (pack z X front.length)) (.step (state C H (pack z Y ret))) j ∧
      j≤fee u.n+1 ∧ Frame (directory T u.n) (physical u.n) X Y ∧
      kept (directory T u.n) (physical u.n) u Y ∧ Gauss.Result T u z b n (seed ok).x.line Y ∧
      Start (link front (save T) ret back) u (pack z Y ret) (n+fee u.n) := by
  obtain ⟨Y,r,l,h,g⟩:=bootRun big even legal ok a win launch
  obtain ⟨j,sm,t,q⟩:=FieldCPU.run sc C H weights front back ret r pre space
  have e : n+j≤n+fee u.n:=Nat.add_le_add_left sm n
  exact ⟨Y,_,q,Nat.succ_le_succ sm,l,h,g,
    ⟨⟨Nat.le_trans retAt (Nat.le_add_right _ _),fun i=>Nat.le_trans (t.moves.2 i) e⟩,
      Nat.le_trans t.prog e,Nat.le_trans t.rows e,Nat.le_trans t.pairs e,Nat.le_trans t.columns e⟩⟩

theorem frame {S : FiveStore.Store F} (h : kept D N u X)
    (_buf : Buffer T S N w D X) (room : D+64*N≤X.ix (header T+1)) (pos : 2≤N)
    (f : StencilRelink.Frame T N D X Y) :
    kept D N u Y ∧ D+64*N≤Y.ix (header T+1) := by
  refine ⟨⟨?_,?_⟩,Nat.le_trans room f.base⟩
  · rw [f.free _ (by unfold slot;omega) (by unfold slot;omega)]
    exact h.1
  rw [f.free _ (by unfold slot;omega) (by unfold slot;omega)]
  exact h.2

#print axioms bootPhysical
#print axioms frame
end WordRAM.FieldCPU.Seal
