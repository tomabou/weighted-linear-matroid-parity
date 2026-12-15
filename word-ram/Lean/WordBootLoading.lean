import WordBootEntry
import WordBootBasisBudget

/-! Interface from the now-physical cold computation to the reachable
phase engine. In the large branch only the final attaching transition
(clock/port placement and live price handles) is supplied as a premise. -/
namespace WordBootLoading
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordRAM.FieldCPU (state)
open WordRAM.FieldCPU.Gauss (Result charge)
open WordBootWithPrices (program)
open WordBootBasis (attach cost)
open WordBootBasisBudget (oldBound cap)
open WordRelative.Source (Full Good boot seed)
open RollCode (pack Tape)
open TensorBlocks (Table)
open PortController (span grand)

set_option maxRecDepth 7000
set_option maxHeartbeats 1800000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P]
  [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {b f : Nat} {u : Input F P} {sc : Scalars P} {T : Table} {C : Codec F f}

def prior (u : Input F P) := 1743*u.m*u.n+32*u.g+16*(u.m/2)+38

theorem load {ret rate renew start extra K : Nat} {tail : List Code} {w : Nat→Int}
    (L : Restricted T C (rom b C u w) (program T attach ret tail) sc u rate renew)
    (full : Full u) {W : Nat}
    (bounded : ∀ i<u.g,(w i).natAbs≤W) (correct : WordBootWeightSpec.weightsOK u sc w)
    (tiny : Small b (max 12 (WordBootStart.width u))) (phys : Small b (oldBound u))
    (sites : Small b 566) (field : Small b ((u.m+1)*span u+2))
    (price : Small b (2*(2*(u.g*W)+W+1))) (basis : Small b (6*grand u))
    (mainRoom : Small b K) (mainCap : 2*(u.g*W)+2≤K)
    (phaseRoom : Small b (cap T ret tail u))
    (base : 5≤start) (parity : 6*(u.m/2)+6≤start)
    (twoCost : prior u+3≤start) (startCost : prior u+cost u+charge u+extra≤start)
    (connect : ∀ (ok : Good T sc u (boot T sc u)) (z : Ctrl F P) (H : File b) (Y : Tape F),
      WordBootBasis.Ready ok w K H →
      Result T u z b (cap T ret tail u) (seed ok).x.line Y →
      ∃ s q, Run C (rom b C u w) (program T attach ret tail)
        (state C H (pack z Y ret)) (.step s) q ∧
        L.atSheet (seed ok).x s ∧ q+L.bank (seed ok).x s≤extra) :
    WordRAM.Native.Loading L start := by
  constructor
  · intro hz
    exact ⟨5,WordBootEntry.empty (C:=C) (T:=T) sc attach ret tail w tiny hz,base⟩
  · intro hp
    exact ⟨_,WordBootEntry.odd (C:=C) (T:=T) sc attach ret tail w tiny hp,parity⟩
  · intro t
    have legal := WordRelative.Source.legal full (by omega : u.m≠0)
    obtain ⟨o,p,r,e,fee⟩ := WordBootEntry.rankTwo (C:=C) (T:=T) (sc:=sc) attach ret tail
      legal t bounded correct phys (sites.down (by decide : 479≤566)) price
    refine ⟨o,p,r,e,?_⟩
    unfold prior at twoCost
    omega
  · intro large even ok
    have legal := WordRelative.Source.legal full (by omega : u.m≠0)
    obtain ⟨z,H,Y,p,r,f,q,res⟩ := WordBootBasis.linked (C:=C) ret tail legal even large ok
      bounded correct phys sites field price basis mainRoom mainCap phaseRoom
    obtain ⟨s,t,n,rep,bill⟩ := connect ok z H Y q res
    refine ⟨s,p+t,r.append n,rep,?_⟩
    unfold prior at startCost
    omega

#print axioms load
end WordBootLoading
