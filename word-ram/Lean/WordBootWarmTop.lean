import WordBootWarmAt
import WordBootAtTop

namespace WordBootWarmTop
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootFullWarm (pc0 pc1 code link)
open WordBootWithPrices (program frontWith)
open WordBootBasis (attach)
open WordBootBasisBudget (cap oldBound)
open WordPhaseProgram (entry front)
open WordBootAuxCPU (atPC)
open WordRAM.FieldCPU (state Start)
open WordRAM.FieldCPU.Gauss (Result)
open WordRAM.Native.Low32.Salary.Opening (warm free dirAt)
open WordRelative.Source (Good seed boot)
open RollCode (pack Tape)
open PortController (grand span)
open WordAudit (blockWidth)
open TensorBlocks (Table)
open WordRAM.Native.Birth (First)

set_option maxRecDepth 8500
set_option maxHeartbeats 2500000

variable {b f : Nat} {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P]
  [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
  [OrderedAdd P] {u : Input F P} {sc : Scalars P} {T : Table} {C : Codec F f}

def bill (u : Input F P) :=
  WordBootLoading.prior u+WordBootBasis.cost u+WordRAM.FieldCPU.Gauss.charge u+WordRAM.Native.Low32.Salary.Opening.charge u

theorem linked (tail : List Code) (legal : u.Legal) (even : u.m%2=0) (large : 4≤u.m)
    (ok : Good T sc u (boot T sc u)) {w : Nat→Int} {W K : Nat}
    (bounded : ∀ i<u.g,(w i).natAbs≤W) (correct : WordBootWeightSpec.weightsOK u sc w)
    (space : Small b (oldBound u))
    (codes : Small b (pc0 T+54)) (field : Small b ((u.m+1)*span u+2))
    (price : Small b (2*(2*(u.g*W)+W+1))) (basis : Small b (9*grand u))
    (mainSpace : Small b K) (mainCap : 3*(2*(u.g*W)+2)≤K)
    (safe : Linear.RoomFor b 7 4 K (blockWidth (grand u)) 2 1)
    (cap : Small b (cap T (pc0 T) (warm (pc0 T)++tail) u)) :
    ∃ (x : Ctrl F P) (H : File b) (Y : Tape F) (q : Nat),
      Run C (rom b C u w) (code T tail) (cold C (rom b C u w))
        (.step (state C H (pack x Y (pc1 T)))) q ∧ q≤bill u ∧ First ok w K H ∧
      WordRAM.Native.Low32.Salary.Cash.Live sc H.main (grand u) (free u) (seed ok).x (dirAt u) ∧
      Result T u x b (WordBootBasisBudget.cap T (pc0 T) (warm (pc0 T)++tail) u) (seed ok).x.line Y ∧
      Y.ix (StencilPort.header T+1)=WordRAM.FieldCPU.Gauss.topAt T u ∧
      x.result=[] ∧
      Start (code T tail) u (pack x Y (pc1 T))
        (WordBootBasisBudget.cap T (pc0 T) (warm (pc0 T)++tail) u+55) := by
  let I := rom b C u w
  have pc : 566≤pc0 T := by
    have e : (frontWith attach).length≤pc0 T := by
      unfold pc0 WordPhaseProgram.entry program WordRAM.FieldCPU.Gauss.program WordRAM.FieldCPU.Gauss.linkCore
      simp only [List.length_append]
      omega
    have l : (frontWith attach).length=567 := by
      rw [frontWith,List.length_append,WordBootLinked.length,WordBootBasis.length]
    omega
  obtain ⟨x,H,Y,q,r,fee,ready,result,hi,empty,launch⟩ := WordBootAtTop.basis (C:=C) (pc0 T)
    (warm (pc0 T)++tail) legal even large ok bounded correct space
    (codes.down (by omega)) field price (basis.down (by omega)) mainSpace (by omega) cap
  obtain ⟨D,t,r',fee',done,cash⟩ := WordBootWarmAt.segment (C:=C) (I:=I) (x:=x) (Y:=Y)
    (front T attach) tail (code T tail) (pc0 T) (WordPhaseProgram.front_length T attach)
    (link T tail) codes ok ready correct bounded mainCap basis (codes.down (by omega)) safe
  change Run C I (code T tail) (cold C I) (.step (state C H (pack x Y (pc0 T)))) q at r
  let cr := WordBootBasisBudget.cap T (pc0 T) (warm (pc0 T)++tail) u
  have up (z : Nat) (hz : z≤cr) : z≤cr+55 := Nat.le_trans hz (Nat.le_add_right _ _)
  have after : Start (code T tail) u (pack x Y (pc1 T)) (cr+55) := by
    refine ⟨⟨?_,fun j=>up _ (launch.moves.2 j)⟩,up _ launch.prog,up _ launch.rows,
      up _ launch.pairs,up _ launch.columns⟩
    exact Nat.add_le_add_right launch.moves.1 _
  have run : Run C I (code T tail) (cold C I) (.step (state C D (pack x Y (pc1 T)))) (q+t) := r.append r'
  refine ⟨x,D,Y,q+t,run,?_,done,cash,result,hi,empty,after⟩
  unfold bill WordBootLoading.prior
  omega

#print axioms linked
end WordBootWarmTop
