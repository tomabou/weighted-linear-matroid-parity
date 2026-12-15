import WordClockStamp
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}



namespace Alarm
open WordClockMin (pair score bid face role hgt both falling)
open WordSize (mainAxis maxPrice)
open WordSize
variable {α β γ η : Nat→Int} {X Y Z : Lex P} {A B D G : Int} {g : Nat × Nat}


/-- One native comparison for *all* alarms. Each stamp uses two
cached rows (half-offset+half-offset, sender+idle or sender+tip).
The common origin pivot uses -origin and a zero row. -/
theorem Stamp.branch (q : Stamp (u:=u) sc a X A B α β)
    (z : Stamp (u:=u) sc a Y D G γ η)
    {K : Nat} (p : TripleTable H V M m r w K)
    (left middle right last : Adr) (target : Nat)
    (fst : fetch code σ = .prepare (pairTerms left middle right last))
    (snd : fetch code (next σ) = .branch digitRow compareGram target)
    (ord : (WordRAM.order r w).filterMap dec=(List.range (grand u)).reverse)
    (ai : V (labelAt σ left)=fill dec α ∧ M (labelAt σ left)=A)
    (aj : V (labelAt σ middle)=fill dec β ∧ M (labelAt σ middle)=B)
    (ak : V (labelAt σ right)=fill dec γ ∧ M (labelAt σ right)=D)
    (al : V (labelAt σ last)=fill dec η ∧ M (labelAt σ last)=G)
    (active : ∀ i∈[left,middle,right,last],labelAt σ i<m)
    (max : Small b (4*K))
    (room : Room b 4 1 16 w) :
    ∃ q, Run C I code ⟨σ,H⟩
      (.step ⟨if X≤Y then go (next σ) target else next (next σ),
        setup σ H (pairTerms left middle right last)⟩) q ∧
      q ≤ 113+387*r+77*w ∧ TripleTable (setup σ H (pairTerms left middle right last)) V M m r w K := by
  have test : X≤Y ↔ X+ -Y ≤ 0 := by grind only
  simp only [test]
  refine p.quad (sc:=sc) left middle right last target fst snd ord ai.1 aj.1 ak.1 al.1 ?_ ?_ active max room
  · have l := q.amount.add z.amount.neg
    rw [ai.2,aj.2,ak.2,al.2,show A+B+ -D+ -G=A+B+ -(D+G) by omega]
    rw [show (fun i => α i+β i+ -γ i+ -η i)=(fun i => α i+β i+ -(γ i+η i))
      by funext i;omega]
    exact l
  intro l _
  have := q.centered l;have := z.centered l;dsimp only;omega

#print axioms Stamp.branch
end Alarm
end WordRAM.Native
