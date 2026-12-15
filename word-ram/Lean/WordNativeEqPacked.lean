import WordNativeEquality

/-! Fetch signed terms from the actual instruction list, and decide
whether their exact represented value is zero by one blocked-Gram
comparison. This is the equality used by the contact donor scan. -/
namespace WordRAM.Native.Equality
open Lean.Grind Ordinary WordGram WordForest25 ParityCode ParityPrice WordPairMachine
open WordRelative WordRadixTrace WordTags

set_option maxRecDepth 7600
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {b f m r w K : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {prog : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {ls : List Nat} {X : Lex P} {v : Nat→Int}

def check (xs : Args) (target : Nat) := [.prepare xs,branch digitRow compareGram target]

theorem testPacked (p : TripleTable H V M m r w K) (xs : Args) (target : Nat)
    (first : fetch prog σ=.prepare xs)
    (second : fetch prog (next σ)=branch digitRow compareGram target)
    (legal : ∀ e∈xs,labelAt σ e.1<m ∧ e.2.natAbs≤1)
    (ord : (WordRAM.order r w).filterMap dec=ls.reverse)
    (matched : combination V (resolve σ xs)=fill dec v)
    (sem : Piece sc ls X (row M (resolve σ xs)).1 v)
    (sm : small32 v ls.reverse)
    (sk : Small b xs.length) (one : Small b 1)
    (neg : atReg (setup σ H xs).env .scale (-1))
    (cap : Small b (xs.length*K)) (room : Room b xs.length 1 16 w) :
    ∃ k, Run C I prog ⟨σ,H⟩
      (.step ⟨if X=0 then go (next σ) target else next (next σ),setup σ H xs⟩) k ∧
      k≤20+23*xs.length+queryCost r w xs.length ∧ TripleTable (setup σ H xs) V M m r w K := by
  have prep : Tick C I prog ⟨σ,H⟩ (.step ⟨next σ,setup σ H xs⟩) (setupCost xs+1) := by
    unfold Tick
    rw [first]
    exact .prepare sk (fun i h=>one.down (legal i h).2)
  have upd := p.kept σ xs
  obtain ⟨call,blk,dig⟩ := setup_ok (σ:=σ) (xs:=xs) sk p.br p.bw
  have a : Eval (setup σ H xs).main (setup σ H xs).env digitRow (row M (resolve σ xs)).1 (4+xs.length*17) := by
    have len : atReg (setup σ H xs).env .terms (resolve σ xs).length := by
      simpa only [resolve,List.length_map] using call.terms
    have price : Small b ((resolve σ xs).length*(1*K)) := by
      simpa only [resolve,List.length_map,Nat.one_mul] using cap
    have g := digit_eval (r:=0) (d:=0) len blk dig (staged H.main xs sk one legal) p.size price upd.main
    simpa only [resolve,List.length_map,setup] using g
  have room' : Room b (resolve σ xs).length 1 16 w := by simpa only [resolve,List.length_map] using room
  have call' : Call (setup σ H xs).env (resolve σ xs).length r w := by simpa only [resolve,List.length_map] using call
  obtain ⟨z,j,e,_,s,fee⟩ := WordRAM.compare_ok call' (staged H.aux xs sk one legal) upd.aux upd.norm room'
  rw [project_scan dec _ v _ (congrFun matched),ord] at s
  obtain ⟨q,re,ret⟩ := step (σ:=next σ) (C:=C) (I:=I) second neg one a e (sem.equal sm s)
  refine ⟨setupCost xs+1+q,Run.more prep re,?_,upd⟩
  simp only [resolve,List.length_map] at fee
  unfold setupCost
  omega

#print axioms testPacked
end WordRAM.Native.Equality
