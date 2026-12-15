import WordBootInput
import WordBootBasisBudget

/-! For a fixed finite field, recipe table, and continuation, the cold
prefix is one fixed Word-RAM program, with an explicit logarithmic
word size chosen from the input length and weight-bound degree. -/
namespace WordBootCertified
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordRAM.FieldCPU (state)
open WordRAM.FieldCPU.Gauss (Result charge)
open WordBootWithPrices (program)
open WordBootBasis (attach cost)
open WordBootBasisBudget (bits oldBound cap)
open WordRelative.Source (Good seed boot)
open RollCode (pack Tape)
open TensorBlocks (Table)

set_option maxRecDepth 7000
set_option maxHeartbeats 1800000

def weightBound (n W : Nat) := 2*(2*(n*W)+W+1)

theorem native (T : Table) (ret : Nat) (tail : List Code) (d m g : Nat)
    {F : Type} [Lean.Grind.Field F] [DecidableEq F] [Fintype F]
    (A : Nat→Nat→F) (w : Nat→Int)
    (legal : (integerInput m g A w).Legal) (even : m%2=0) (large : 4≤m)
    (bound : ∀ i<g,(w i).natAbs≤(2*g+2)^d) :
    let u := integerInput m g A w
    let b := bits T ret tail d u.n
    let C := finiteCodec F
    let I := rom b C u w
    let K := weightBound g ((2*g+2)^d)
    ∃ (ok : Good T rational u (boot T rational u)) (x : Ctrl F ℚ) (H : File b) (Y : Tape F) (q : Nat),
      Run C I (program T attach ret tail) (cold C I) (.step (state C H (pack x Y ret))) q ∧
      q≤1743*u.m*u.n+32*u.g+16*(u.m/2)+38+cost u+charge u ∧ WordBootBasis.Ready ok w K H ∧
      Result T u x b (cap T ret tail u) (seed ok).x.line Y := by
  let u := integerInput m g A w
  let C := finiteCodec F
  let b := bits T ret tail d u.n
  let W := (2*g+2)^d
  let K := weightBound g W
  have wBound : W≤(u.n+2)^d := Nat.le_refl _
  have evenU : u.m%2=0 := even
  have largeU : 4≤u.m := large
  obtain ⟨_,ok⟩ := WordRelative.Source.bootPath T rational (u:=u) legal evenU largeU
  obtain ⟨s,pc,field,price,space,main,all⟩ := WordBootBasisBudget.all T ret tail legal evenU wBound
  have km : Small b K := price
  have kc : 2*(u.g*W)+2≤K := by unfold K weightBound; change 2*(g*W)+2≤_; omega
  obtain ⟨x,H,Y,q,go,fee,h,p⟩ := WordBootBasis.linked (C:=C) ret tail legal evenU largeU ok
    bound (integerWeights m g A w) s pc field price space km kc all
  exact ⟨ok,x,H,Y,q,go,fee,h,p⟩

#print axioms native
end WordBootCertified
