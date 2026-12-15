import WordCPUMixed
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

variable {K : Nat} {ls : List Nat} {X Y Z : Lex P} {α β γ η : Nat→Int}

theorem Piece.neg {u : Int} (p : Piece sc ls X u α) :
    Piece sc ls (-X) (-u) (fun l => -α l) := by
  have s := negative p.aux
  rw [show -(X+X) = -X + -X by grind only] at s
  exact ⟨s,(WordSize.Axis.scalar sc).neg p.main⟩

theorem TripleTable.quad (p : TripleTable H V M m r w K)
    (left middle right last : Adr) (target : Nat)
    (first : fetch code σ = .prepare (pairTerms left middle right last))
    (second : fetch code (next σ) = .branch digitRow compareGram target)
    (ord : (WordRAM.order r w).filterMap dec=ls.reverse)
    (ai : V (labelAt σ left)=fill dec α)
    (aj : V (labelAt σ middle)=fill dec β)
    (ak : V (labelAt σ right)=fill dec γ)
    (al : V (labelAt σ last)=fill dec η)
    (e : Piece sc ls X (M (labelAt σ left)+M (labelAt σ middle)+ -M (labelAt σ right)+ -M (labelAt σ last))
        (fun i => α i+β i+ -γ i+ -η i))
    (sm : small32 (fun i => α i+β i+ -γ i+ -η i) ls.reverse)
    (active : ∀ i∈[left,middle,right,last],labelAt σ i<m)
    (cap : Small b (4*K))
    (room : Room b 4 1 16 w) :
    ∃ q, Run C I code ⟨σ,H⟩
      (.step ⟨if X≤0 then go (next σ) target else next (next σ),
        setup σ H (pairTerms left middle right last)⟩) q ∧
      q ≤ 113+387*r+77*w ∧ TripleTable (setup σ H (pairTerms left middle right last)) V M m r w K := by
  let xs : Args := pairTerms left middle right last
  have legal : ∀ e ∈ xs, labelAt σ e.1 < m ∧ e.2.natAbs ≤ 1 := by
    simpa [xs,pairTerms] using active
  have sk : Small b xs.length := room.digitSum.down (show 4≤64 by decide)
  have sa : Small b 1 := sk.down (show 1≤4 by decide)
  have start : Tick C I code ⟨σ,H⟩ (.step ⟨next σ,setup σ H xs⟩) (setupCost xs+1) := by
    unfold Tick
    simp only [first]
    exact .prepare sk (fun e he => sa.down (legal e he).2)
  obtain ⟨call,bl,dg⟩ := setup_ok (σ:=σ) (xs:=xs) sk p.br p.bw
  have updated := p.kept σ xs
  let ys := pairTerms (labelAt σ left) (labelAt σ middle) (labelAt σ right) (labelAt σ last)
  have primary : Eval (setup σ H xs).main (setup σ H xs).env digitRow
      (M (labelAt σ left)+M (labelAt σ middle)+ -M (labelAt σ right)+ -M (labelAt σ last)) 72 := by
    have ok : Small b (ys.length*(1*K)) := by simpa [ys,pairTerms] using cap
    have result := digit_eval (xs:=ys) (r:=0) (d:=0) call.terms bl dg
      (staged H.main xs sk sa legal) p.size ok updated.main
    rw [show (WordGram.row M ys).1=M (labelAt σ left)+M (labelAt σ middle)+ -M (labelAt σ right)+ -M (labelAt σ last)
      by simp only [WordGram.row,ys,pairTerms];omega] at result
    exact result
  obtain ⟨z,q,aux,_,sgn,fee⟩ := WordRAM.compare_ok (xs:=ys) call
    (staged H.aux xs sk sa legal) updated.aux updated.norm room
  have matchRows (c : Coord) :
      combination V ys c=fill dec (fun i=>α i+β i+ -γ i+ -η i) c := by
    cases eq : dec c <;> simp [ys,pairTerms,combination,ai,aj,ak,al,fill,eq]
    omega
  rw [project_scan dec _ (fun i=>α i+β i+ -γ i+ -η i) _ matchRows,ord] at sgn
  have choose := e.choice sm sgn
  have run := Do.branch (C:=C) (I:=I) (σ:=next σ) (H:=setup σ H xs) (target:=target)
    primary aux
  unfold chosen at run
  simp only [choose] at run
  refine ⟨_,.more start (.one (p:=72+q+4) ?_),?_,updated⟩
  · unfold Tick
    simp only [second]
    exact run
  change q ≤ 4+r*387+(4+w*77) at fee
  change 28+(72+q+4)≤_
  omega


#print axioms TripleTable.quad
end WordRAM.Native
