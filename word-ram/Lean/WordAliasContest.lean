import WordAliasQuote
import WordClockTournament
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
open WordClockMin (scan task role hgt falling first bid face score pair both)
open Stitch Reopen PortChart.Exit.RoundState
variable {α β γ η : Nat→Int} {X Y Z L R : Lex P} {g : Nat × Nat}
  {ok : Rotor.Ready sc u a} {D E : PortLedger.Record} {bill : Bill}
  {post : Sheet F P} {K : Nat}



open WordClockTrace (contests)
open WordClockMin (jobs)
open FiveIndexCost (depth counters)
theorem aliasContest (ready : ReadyClock sc u a)
    {s : Nat × Nat} (hit : (g,s)∈contests (task a))
    (p : Virtual.Table H V M m r w K)
    (left middle right last : Adr) (target : Nat)
    (fst : fetch code σ = .prepare (Virtual.args left middle right last))
    (snd : fetch code (next σ) = .branch Alias.digitRow Alias.compareGram target)
    (ord : (WordRAM.order r w).filterMap dec=(Ground u).reverse)
    (ok : ∀ c n,dec c=some n → n∈Ground u)
    (ai : Label sc (Ground u) V M dec m (labelAt σ left) (legs sc a g).1)
    (aj : Label sc (Ground u) V M dec m (labelAt σ middle) (legs sc a g).2)
    (ak : Label sc (Ground u) V M dec m (labelAt σ right) (legs sc a s).1)
    (al : Label sc (Ground u) V M dec m (labelAt σ last) (legs sc a s).2)
    (max : Small b (8*K))
    (room : Room b 8 1 16 w) :
    ∃ q, Run C I code ⟨σ,H⟩
      (.step ⟨if FiveScan.earlier (task a) g s then go (next σ) target else next (next σ),
        setup σ H (Virtual.args left middle right last)⟩) q ∧
      q ≤ 268+2427*r+209*w ∧ Virtual.Table (setup σ H (Virtual.args left middle right last)) V M m r w K := by
  obtain ⟨l,z⟩ := (WordClockTrace.actual _).1 _ hit
  have lhs := quotePair (g:=g) ready.1 ready.2 l.plus l.right l.other
  have rhs := quotePair (g:=s) ready.1 ready.2 z.plus z.right z.other
  simp only [WordClockMin.compare sc,decide_eq_true_eq]
  exact lhs.aliased rhs p left middle right last target fst snd ord ok ai aj ak al max room

#print axioms aliasContest
end Alarm
end WordRAM.Native
