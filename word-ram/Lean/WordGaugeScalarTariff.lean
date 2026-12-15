import WordGaugeScalarGift
namespace WordRAM.Native.Low32.Flat.Main
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Reopen Reopen.Gauge
open PortController (span grand)
open WordRelative.Source
open Ingest (dir)
open WordWide (lit)
open WordSize (mainAxis)
open Ordinary
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 2000000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {r t i j b n m k B K A D : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
  {x : Sheet F P} {old h y z : Mem b} {ρ : Env b} {X Y : ParityPrice.Lex P} {s : Int}

/-- Explicit quadratic tariff for both drive and main, with no alphabet
cardinality or primary magnitude in the instruction count. -/
theorem tariff {g:Nat} (size:(axes x).length≤6*g) (cs:x.book.cs.length≤2*g) :
    billOf x g ≤ 500000*((g+1)*(g+1)) := by
  have cnt : count x ≤ 14*g:=by unfold count steps;omega
  have n : total x≤8*g:=by unfold total;omega
  have p := Nat.mul_le_mul (show 103+30*x.book.cs.length≤163*(g+1) by omega)
    (show x.book.cs.length+(axes x).length≤8*(g+1) by omega)
  have q := Nat.mul_le_mul (show 12+14220*(g+1)≤14232*(g+1) by omega)
    (show count x≤14*(g+1) by omega)
  have r := Nat.mul_le_mul (show total x≤8*(g+1) by omega)
    (show 4+g*140+3≤147*(g+1) by omega)
  have v:=Nat.mul_le_mul_left (g+1) (show 1≤g+1 by omega)
  rw [Nat.mul_one] at v
  rw [Nat.mul_mul_mul_comm] at p q r
  rw [show billOf x g =
      30+(103+30*x.book.cs.length)*(x.book.cs.length+(axes x).length)+
      24*(axes x).length+183*x.book.cs.length+(12+14220*(g+1))*count x+
      (((53+(4+(axes x).length*92))+(4+count x*181))+
        (listing x+((4+total x*(4+g*140+3))+(4+total x*(4+1*158+3)))))+1 by rfl]
  unfold listing;omega

theorem reached (re : Reach T sc u x) :
    billOf x (grand u) ≤ 500000*((grand u+1)*(grand u+1)) := by
  obtain ⟨ok,_,_,_,_,act⟩:=re.authorized
  have small := act.hist.place.bound act.hist.valid.final ok.state.mounted.st.escrow.unique
  have eq : (axes x).length=2*(grand u+x.book.cs.length) :=
    RoundState.countAxes ok.state.mounted.st ok.state.even
  exact tariff (by omega) (by omega)

#print axioms reached
end WordRAM.Native.Low32.Flat.Main
