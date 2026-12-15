import WordCPURestricted
import WordPriceReach
import WordCPUDispatch

namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source

set_option maxHeartbeats 2200000
set_option maxRecDepth 5600
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}


theorem Enabled.catalogue (h : Enabled T sc u a) : a.line.desk.s.Catalogue sc :=
  h.reached.authorized.1.state.mounted.st.armed.ready.live.book

theorem Enabled.sender (h : Enabled T sc u a) (input : WordSize.Axis.Integers sc u W)
    (x : a.line.desk.s.Sender) :
    (WordSize.Axis.scalar sc).Small (WordSize.maxPrice u W) (a.line.desk.s.g.h x.val).main :=
  (WordSize.localBound h.big h.even h.legal input h.reached).1.history x.val
    (h.reached.authorized.1.state.mounted.st.armed.ready.live.live x.property)

structure Panel (h : Enabled T sc u a) (H : File b)
    (names : Nat → a.line.desk.s.Sender) (dec : Coord → Option Nat) (m r w : Nat) : Prop where
  br : atReg H.env .blocks r
  bw : atReg H.env .width w
  ord : (WordRAM.order r w).filterMap dec = a.line.desk.s.ls.reverse
  aux : Table H.aux (centered h.catalogue names dec) m r w
  main : ∀ l < m, (WordSize.Axis.scalar sc).R (mainAt a.line.desk.s names l)
    (get H.main .digit 0 l 0)

variable {h : Enabled T sc u a} {names : Nat → a.line.desk.s.Sender} {dec : Coord → Option Nat}

theorem Panel.kept (p : Panel h H names dec m r w) (σ : State b f) (args : Args) :
    Panel h (setup σ H args) names dec m r w := by
  refine ⟨?_,?_,p.ord,stage_table σ args p.aux,?_⟩
  · simpa [setup,atReg,bind] using p.br
  · simpa [setup,atReg,bind] using p.bw
  intro i mi
  simp only [setup,stage_data _ _ _ (.inr rfl)]
  exact p.main i mi

theorem Panel.branch (p : Panel h H names dec m r w) (input : WordSize.Axis.Integers sc u W)
    (x y j k : Adr) (target : Nat)
    (first : fetch code σ = .prepare (pairTerms x y j k))
    (second : fetch code (next σ) = .branch digitRow compareGram target)
    (cap : Small b (4*WordSize.maxPrice u W))
    (active : ∀ i ∈ [x,y,j,k], labelAt σ i < m)
    (sk : Small b 4) (room : Room b 4 1 4 w) :
    ∃ q, Run C I code ⟨σ,H⟩
      (.step ⟨if win a.line.desk.s names (labelAt σ x) (labelAt σ y) (labelAt σ j) (labelAt σ k)
          then go (next σ) target else next (next σ), setup σ H (pairTerms x y j k)⟩) q ∧
      q ≤ 112 + 387*r + 77*w ∧ Panel h (setup σ H (pairTerms x y j k)) names dec m r w := by
  have main (l : Nat) : ∃ z, (WordSize.Axis.scalar sc).R (mainAt a.line.desk.s names l) z ∧
      z.natAbs ≤ WordSize.maxPrice u W := h.sender input (names l)
  let M := fun l => (main l).choose
  have rel (l) : (WordSize.Axis.scalar sc).R (mainAt a.line.desk.s names l) (M l) :=
    (main l).choose_spec.1
  have read (l) (ml : l<m) : get H.main .digit 0 l 0 = M l :=
    (WordSize.Axis.scalar sc).unique (p.main l ml) (rel l)
  obtain ⟨q,run,bound⟩ := branch_pair C I code x y j k target first second h.catalogue names dec
    p.ord p.br p.bw p.aux M (WordSize.Axis.scalar sc) (fun g e => WordSize.Axis.ordered g e)
    rel read (fun l => (main l).choose_spec.2) cap active sk room
  exact ⟨q,run,bound,p.kept σ _⟩

#print axioms Enabled.sender
#print axioms Panel.branch
end WordRAM.Native
