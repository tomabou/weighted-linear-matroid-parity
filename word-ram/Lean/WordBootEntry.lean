import WordBootBasis

/-! The small branches are part of the same program that will receive the
general-input phase engine. Equality with the source answer is exact. -/
namespace WordBootEntry
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordRAM.FieldCPU.Gauss (suffix)
open WordRelative.Source (Good boot seed two)
open WordBootWithPrices (frontWith program)
open TensorBlocks (Table)

set_option maxRecDepth 7000
set_option maxHeartbeats 1600000

def tailCode (T : Table) (stage : Nat→List Code) (ret : Nat) (tail : List Code) :=
  stage 480 ++ suffix T (frontWith stage).length ret tail

theorem header_eq (T : Table) (stage : Nat→List Code) (ret : Nat) (tail : List Code) :
    program T stage ret tail = WordBootStart.prog
      (WordBootWeightInit.code ++ WordBootWeightProgram.code WordBootMain.P1.length ++
        WordBootWinner.reset ++ WordBootPivotLayout.code WordBootWinner.front.length ++
        WordBootRankTwo.code 474 480 ++ tailCode T stage ret tail) := by
  rw [WordBootWithPrices.program_eq]
  simp only [WordBootRankTwo.prog,WordBootWinner.prog,WordBootWinner.front,WordBootMain.P2,
    WordBootMain.P1,WordBootMain.P0,WordBootStart.prog,tailCode,List.append_assoc]

variable {b f : Nat} {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P]
  [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {C : Codec F f} {T : Table}

omit [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem empty (sc : Scalars P) (stage : Nat→List Code) (ret : Nat) (tail : List Code) (w : Nat→Int)
    (room : Small b (max 12 (WordBootStart.width u))) (z : u.m=0) :
    Run C (rom b C u w) (program T stage ret tail) (cold C (rom b C u w)) (.finish (some [])) 5 := by
  rw [header_eq]
  exact WordBootDegenerate.empty sc _ w room z

omit [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem odd (sc : Scalars P) (stage : Nat→List Code) (ret : Nat) (tail : List Code) (w : Nat→Int)
    (room : Small b (max 12 (WordBootStart.width u))) (z : u.m%2=1) :
    Run C (rom b C u w) (program T stage ret tail) (cold C (rom b C u w)) (.finish none) (6*(u.m/2)+6) := by
  rw [header_eq]
  exact WordBootDegenerate.odd sc _ w room z

theorem rankTwo (stage : Nat→List Code) (ret : Nat) (tail : List Code) (legal : u.Legal) (rank : u.m=2)
    {w : Nat→Int} {W : Nat} (bounded : ∀ i<u.g,(w i).natAbs≤W)
    (correct : WordBootWeightSpec.weightsOK u sc w)
    (space : Small b (WordBootWinner.budget u+59*u.m*u.n)) (room : Small b 479)
    (price : Small b (2*(2*(u.g*W)+W+1))) :
    ∃ ans q, Run C (rom b C u w) (program T stage ret tail) (cold C (rom b C u w))
        (.finish ans) q ∧ reveal ans=two sc u ∧ q≤1743*u.m*u.n+32*u.g+16*(u.m/2)+41 := by
  let r := tailCode T stage ret tail
  obtain ⟨z,H,p,run,f,hx,_,bd⟩ := WordBootWinner.input (C:=C) (sc:=sc)
    (WordBootRankTwo.code 474 480++r) legal (by omega) bounded correct space
      (room.down (by decide : 473≤479)) price
  have le : u.n≤WordBootWinner.budget u := by
    have e : u.n≤WordBootStart.width u := by unfold WordBootStart.width Address.initial; omega
    unfold WordBootWinner.budget
    omega
  have n := space.down (show u.n≤_ from by omega)
  have g := n.down (show u.g≤u.n from by unfold Input.n; omega)
  have l := space.down (bd.2 30)
  obtain ⟨ans,q,r2,_,fq,same⟩ := WordBootRankTwo.rank2 (C:=C) (H:=H) 480 r w hx rank room g n l
  have pr : WordBootRankTwo.prog 480 r=program T stage ret tail := by
    rw [WordBootWithPrices.program_eq]
    rfl
  exact ⟨ans,p+q,pr ▸ (run.append r2),same.trans (WordBootLinked.twoExact legal rank hx),by omega⟩

#print axioms rankTwo
end WordBootEntry
