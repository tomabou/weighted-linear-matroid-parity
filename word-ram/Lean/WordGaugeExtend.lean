import WordGaugeBalanced
namespace WordRAM.Native.Low32.Flat.Balanced
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Reopen Reopen.Gauge
open PortController (span)
open WordRelative.Source
open Ingest (dir)
open Ordinary
set_option linter.unusedSectionVars false
set_option maxRecDepth 7400
set_option maxHeartbeats 2600000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {r t i j b n : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
open PortController (grand)
open Reopen.Gauge.Word (Shadow Low Fine WordOf center target Bank)
variable {x : Sheet F P} {old h y : Mem b} {p q : Lex P} {α β : Nat→Int}
  {ρ : Env b} {k l m : Nat} {s : Int}

structure Extend (h : Mem b) (w : Books P) (xs : List Nat) (r : Nat) : Prop
    extends Tape h w xs dir r where
  rev : ∀j<xs.length,get h .gram 1 (dir (atAxis xs j)) 0=addr w r j
  dbl : ∀j<w.cs.length,Op h (r+steps w xs+2*j) (dir (tip w (key w j))) (dir (tip w (key w j))) 1
  aim : ∀j<w.cs.length,Op h (r+steps w xs+2*j+1)
    (get h .gram 1 (dir (tip w (key w j))) 0).toNat (r+steps w xs+2*j) (-1)

theorem Extend.kept {xs : List Nat} (e : Extend old w xs r)
    (fr : Frame old h n t) : Extend h w xs r := by
  refine ⟨⟨fun i hi=>fr.op (e.links _ hi),fun i hi=>fr.op (e.roll _ hi),
    fun i hi=>fr.op (e.leaf _ hi)⟩,fun i hi=>(fr.tape _ _).trans (e.rev _ hi),
    fun i hi=>fr.op (e.dbl _ hi),?_⟩
  intro i hi
  rw [fr.tape]
  exact fr.op (e.aim i hi)

end WordRAM.Native.Low32.Flat.Balanced
