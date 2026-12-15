import WordGaugeScalarTariff
import WordGaugeScalarPower
import WordGaugeClassArmed

/-! Exact narrow-class phase overhead, separate from the field edit
and the clock invoice. Dimension growth is charged, not assumed free. -/
namespace WordRAM.GaugeRelocated
open Lean.Grind WordRAM WordRAM.Native ParityCode
open WordRAM.Native.Low32.Flat.Main (billOf tariff degree)

set_option maxHeartbeats 1200000

theorem classPrice {g m : Nat} (mG : m≤8*g) :
    total m g≤700*((g+1)*(g+1)) := by
  have h : m≤8*(g+1) := by omega
  have one : 1≤g+1 := by omega
  have p : 11+31*m≤259*(g+1) := by omega
  have wide := Nat.mul_le_mul_left (g+1) p
  have first : 12+19*m≤164*(g+1) := by omega
  have fg := Nat.mul_le_mul_right (164*(g+1)) one
  have rf : (g+1)*(259*(g+1))=259*((g+1)*(g+1)) := by simp only [Nat.mul_assoc,Nat.mul_comm]
  have rg : (g+1)*(164*(g+1))=164*((g+1)*(g+1)) := by simp only [Nat.mul_assoc,Nat.mul_comm]
  rw [rf] at wide
  rw [rg,Nat.one_mul] at fg
  unfold total cost
  have poly : 4+11*m+ (4+m*8+(4+(g+1)*(4+m*14+(4+m*17)+3)))=
      12+19*m+(g+1)*(11+31*m) := by ring
  rw [poly]
  omega

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x : PortChart.Exit.RoundState.Rotor.Sheet F P} {g d : Nat}

open WordRAM.Native.Low32.Flat (axes)
open WordRAM.Native.Low32.Flat.Main (total) in
theorem stageBound (size : (axes x).length≤6*g) (cuts : x.book.cs.length≤2*g) :
    58+8*degree d+(billOf x g+17+GaugeRelocated.total (WordRAM.Native.Low32.Flat.Main.total x) g+1)≤
      (500800+8*degree d)*((g+1)*(g+1)) := by
  have a := tariff (F:=F) (P:=P) (x:=x) size cuts
  have b : WordRAM.Native.Low32.Flat.Main.total x≤8*g := by unfold WordRAM.Native.Low32.Flat.Main.total;omega
  have c := classPrice b
  have q : 1≤(g+1)*(g+1) := Nat.mul_pos (by omega) (by omega)
  have z := Nat.mul_le_mul_right (100+8*degree d) q
  rw [Nat.one_mul] at z
  rw [Nat.add_mul]
  have last : (100+8*degree d)*((g+1)*(g+1))=
      100*((g+1)*(g+1))+(8*degree d)*((g+1)*(g+1)) := Nat.add_mul ..
  rw [Nat.mul_comm ((g+1)*(g+1)) (100+8*degree d),last] at z
  omega

#print axioms stageBound
end WordRAM.GaugeRelocated
