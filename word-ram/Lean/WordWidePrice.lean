import WordPriceAuxWidth
import WordWideRows
namespace WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j k d t B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {z : Frontline F P} {v : Books P} {c : Cutout}

open ParityBud BoardWalk RoundState RoundState.Rotor Reopen
open PortController (span grand)
variable {x y e : Sheet F P} {D E : PortLedger.Record} {bill : Bill}
  {go : Rotor.Ready sc u x} {bs : List Bill} {T : Nat}

open ParityDefect (single)
variable {L : List Nat} {h : Harvest F P} {g : Nat × Nat}
open ParityPriceDigits (count)

variable {X Y Z V : Lex P} {p q r a₀ b₀ : Int} {W : Nat}
open WordRelative.Source


theorem auxOrdered (h : (aux sc).R X p) (g : (aux sc).R Y q) : X.aux ≤ Y.aux ↔ p≤q := by
  have eq := Axis.ordered (sc:=sc) (x:=X.aux+X.aux) (y:=Y.aux+Y.aux) h g
  constructor
  · intro le; apply eq.mp; grind only
  intro le;have := eq.mpr le;grind only

theorem lexOrdered (hp : (mainAxis sc).R X p) (ha : (aux sc).R X a₀)
    (hq : (mainAxis sc).R Y q) (hb : (aux sc).R Y b₀) :
    X≤Y ↔ p≤q ∧ (q≤p → a₀≤b₀) := by
  rw [ParityPrice.compare,Axis.ordered (sc:=sc) (x:=X.main) (y:=Y.main) hp hq,
    Axis.ordered (sc:=sc) (x:=Y.main) (y:=X.main) hq hp,auxOrdered ha hb]

def pack (n : Nat) (p a : Int) := p*(4*2^n)+a

theorem packRoom (m : WordRAM.Fits t p) (b : WordRAM.Fits n a₀) :
    WordRAM.Fits (t+n+2) (pack n p a₀) := by
  have h : p.natAbs+1≤2^t := m
  have le := Nat.mul_le_mul_right (4*2^n) h
  rw [Nat.succ_mul] at le
  unfold WordRAM.Fits pack
  apply Nat.lt_of_le_of_lt (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Nat.pow_add,Nat.pow_add,Nat.mul_assoc (2^t),show 2^n*2^2=4*2^n by omega]
  unfold WordRAM.Fits at b
  simp only [show Int.natAbs 4=4 by decide,show Int.natAbs 2=2 by decide]
  omega

theorem packOrder (both : -2*2^n<a₀ ∧ a₀<2*2^n) (other : -2*2^n<b₀ ∧ b₀<2*2^n) :
    pack n p a₀ ≤ pack n q b₀ ↔ p≤q ∧ (q≤p → a₀≤b₀) := by
  have p0 : 0≤4*(2:Int)^n := by have : (0:Int)<2^n := Int.pow_pos (by decide);omega
  unfold pack
  by_cases lt : p<q
  · have h := Int.mul_le_mul_of_nonneg_right (show p+1≤q by omega) p0
    rw [Int.add_mul,Int.one_mul] at h;omega
  by_cases gt : q<p
  · have h := Int.mul_le_mul_of_nonneg_right (show q+1≤p by omega) p0
    rw [Int.add_mul,Int.one_mul] at h;omega
  have e : p=q := by omega
  subst p;omega

structure Digit (sc : Scalars P) (t n : Nat) (X : Lex P) (v : Int) : Prop where
  read : ∃ p a, (mainAxis sc).R X p ∧ (aux sc).R X a ∧
    WordRAM.Fits t p ∧ WordRAM.Fits n a ∧ v=pack n p a

theorem Digit.fit (h : Digit sc t n X p) : WordRAM.Fits (t+n+2) p := by
  obtain ⟨_,_,_,_,m,b,rfl⟩ := h.read
  exact packRoom m b

theorem Digit.pair (x : Digit sc t n X p) (y : Digit sc t n Y q) :
    ∃ m a, (mainAxis sc).R (X+Y) m ∧ (aux sc).R (X+Y) a ∧
      (-2*2^n<a ∧ a<2*2^n) ∧ p+q = pack n m a := by
  obtain ⟨m₀,i,h,k,_,b,rfl⟩ := x.read
  obtain ⟨m₁,j,g,l,_,c,rfl⟩ := y.read
  have u : (i.natAbs : Int)<2^n := by exact_mod_cast (show i.natAbs<2^n from b)
  have v : (j.natAbs : Int)<2^n := by exact_mod_cast (show j.natAbs<2^n from c)
  exact ⟨_,_,(mainAxis sc).add h g,(aux sc).add k l,by omega,
    by unfold pack;rw [Int.add_mul];omega⟩

theorem Digit.ordered (x : Digit sc t n X p) (y : Digit sc t n Y q)
    (z : Digit sc t n Z a₀) (v : Digit sc t n V b₀) :
    X+Y ≤ Z+V ↔ p+q ≤ a₀+b₀ := by
  obtain ⟨_,_,h,k,b,e⟩ := x.pair y
  obtain ⟨_,_,g,l,c,f⟩ := z.pair v
  rw [e,f,packOrder b c,lexOrdered h k g l]

#print axioms Digit.ordered
end WordSize

