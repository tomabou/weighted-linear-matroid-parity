import WordFredmanNative
import WordCPUDispatch
import WordRelativeClock
import WordPriceScale

/-! Native Gram decision for a nonuniform collection of short expressions.
The bound is on the **combined** digit, not on the sum of absolute component
bounds. The two packed operand banks must already be present; their
construction and update are not a zero-cost part of this theorem. -/
namespace WordRAM.Native.Mixed
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {b f m r w u a x y j k : Nat} {F P : Type} [Field F] [DecidableEq F]
    [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P]
    [OrderedAdd P] [DecidableEq P] [DecidableLE P] {sc : Scalars P} {X : Lex P}
    {H : File b} {σ : State b f} {M : Nat → Int} {V : Store}

structure Banks (H : File b) (m r w u a : Nat) (M : Nat → Int) (V : Store) : Prop where
  blocks : atReg H.env .blocks r
  width : atReg H.env .width w
  table : Table H.aux V m r w
  main : ∀ i<m, get H.main .digit 0 i 0=M i
  mb : ∀ i, (M i).natAbs ≤ u
  vb : ∀ i d, (V i d).natAbs ≤ a
  cap : Small b (4*u)
  four : Small b 4
  room : Room b 4 1 a w

structure Match (sc : Scalars P) (r w : Nat) (M : Nat → Int) (V : Store)
    (x y j k : Nat) (X : Lex P) : Prop where
  main : (WordSize.Axis.scalar sc).R X.main (M x+M y-(M j+M k))
  aux : ∃ (f : Nat → Int) (ord : List Nat) (dec : Coord → Option Nat),
    WordRelative.Tagged sc ord X f ∧
    (order r w).filterMap dec = ord.reverse ∧
    (∀ c, combination V (pairTerms x y j k) c = ((dec c).map f).getD 0) ∧
    WordTags.small32 f ord.reverse

theorem Match.correct (g : Match sc r w M V x y j k X) (z : Int)
    (test : sign z = lexSign (combination V (pairTerms x y j k)) (order r w)) :
    let s := M x+M y-(M j+M k)
    s<0 ∨ s=0 ∧ z≤0 ↔ X≤0 := by
  obtain ⟨f,ord,dec,encoded,ordered,e,bound⟩ := g.aux
  rw [project_scan dec _ _ _ e,ordered,WordTags.radix_agrees _ _ bound,
    WordRadixTrace.horner_reverse] at test
  have m := WordSize.Axis.ordered g.main (WordSize.Axis.scalar sc).zero
  have n := WordSize.Axis.ordered (WordSize.Axis.scalar sc).zero g.main
  have p := WordRadixTrace.aux_nonpos encoded
  have q : X.aux ≤ 0 ↔ (X+X).aux ≤ 0 := by
    change X.aux ≤ 0 ↔ X.aux+X.aux ≤ 0
    grind only
  dsimp only
  rw [choice,ParityPrice.compare]
  change _ ↔ X.main ≤ 0 ∧ (0 ≤ X.main → X.aux ≤ 0)
  rw [m,n,q,p,test,WordRadixTrace.sign32_ne_gt]

theorem Banks.keep (p : Banks H m r w u a M V) (σ : State b f) (xs : Args) :
    Banks (setup σ H xs) m r w u a M V := by
  refine ⟨?_,?_,stage_table σ xs p.table,?_,p.mb,p.vb,p.cap,p.four,p.room⟩
  · simpa [setup,atReg,bind] using p.blocks
  · simpa [setup,atReg,bind] using p.width
  intro i hi
  exact (stage_data σ H.main xs (.inr rfl) _ _ _).trans (p.main i hi)

theorem Banks.branch (p : Banks H m r w u a M V)
    (C : Codec F f) (I : InputROM b f) (code : List Code)
    (x y j k : Adr) (target : Nat)
    (first : fetch code σ = .prepare (pairTerms x y j k))
    (second : fetch code (next σ) = .branch digitRow compareGram target)
    (active : ∀ i ∈ [x,y,j,k], labelAt σ i < m)
    (g : Match sc r w M V (labelAt σ x) (labelAt σ y) (labelAt σ j) (labelAt σ k) X) :
    ∃ q, Run C I code ⟨σ,H⟩
      (.step ⟨if X≤0 then go (next σ) target else next (next σ),setup σ H (pairTerms x y j k)⟩) q ∧
      q ≤ 112+387*r+77*w ∧ Banks (setup σ H (pairTerms x y j k)) m r w u a M V := by
  let xs := pairTerms x y j k
  have legal : ∀ e ∈ xs, labelAt σ e.1 < m ∧ e.2.natAbs ≤ 1 := by
    simpa [xs,pairTerms] using active
  have sk : Small b xs.length := p.four
  have sa : Small b 1 := p.four.down (by decide)
  have start : Tick C I code ⟨σ,H⟩ (.step ⟨next σ,setup σ H xs⟩) (setupCost xs+1) := by
    unfold Tick
    simp only [first]
    exact .prepare sk (fun e he => sa.down (legal e he).2)
  obtain ⟨call,bl,dg⟩ := setup_ok (σ:=σ) (xs:=xs) sk p.blocks p.width
  have pr := primary_eval (x:=labelAt σ x) (y:=labelAt σ y)
    (j:=labelAt σ j) (k:=labelAt σ k) call bl dg
    (staged H.main xs sk sa legal)
    (fun l il => (stage_data σ H.main xs (.inr rfl) 0 l 0).trans (p.main l il)) p.mb p.cap
  obtain ⟨z,h,aux,_,result,fee⟩ := compare_ok (xs:=pairTerms (labelAt σ x)
    (labelAt σ y) (labelAt σ j) (labelAt σ k)) call
    (staged H.aux xs sk sa legal) (stage_table σ xs p.table) p.vb p.room
  have eq := g.correct z result
  have run := Do.branch (C:=C) (I:=I) (σ:=next σ) (H:=setup σ H xs)
    (target:=target) pr aux
  unfold chosen at run
  simp only [eq] at run
  refine ⟨_,.more start (.one (p:=72+h+4) ?_),?_,p.keep _ _⟩
  · unfold Tick
    simp only [second]
    exact run
  change 28 + (72+h+4) ≤ _
  change h ≤ queryCost r w 4 at fee
  rw [WordPairWidth.exact_charge] at fee
  omega


theorem Match.flip (g : Match sc r w M V x y j k X) :
    Match sc r w M V j k x y (-X) := by
  obtain ⟨f,ord,dec,e,ordered,align,bound⟩ := g.aux
  have h := WordRelative.negative e
  rw [show -(X+X) = -X + -X by grind only] at h
  refine ⟨?_,_,ord,dec,h,ordered,?_,?_⟩
  · have p := (WordSize.Axis.scalar sc).neg g.main
    rw [show -(M x+M y-(M j+M k)) = M j+M k-(M x+M y) by omega] at p
    exact p
  · intro c
    have a := align c
    cases z : dec c <;> simp [z,combination,pairTerms] at * <;> omega
  intro i m
  have := bound i m
  dsimp only
  omega

/-- Enough to instantiate a physical row with a split right operand:
one static vector and a reusable per-group displacement. -/
theorem assemble {ord : List Nat} {dec : Coord → Option Nat}
    {f g h : Nat → Int} (ordOk : (order r w).filterMap dec=ord.reverse)
    (main : (WordSize.Axis.scalar sc).R X.main (M x+M y-(M j+M k)))
    (enc : WordRelative.Tagged sc ord X (fun i => g i + f i + h i))
    (small : WordTags.small32 (fun i => g i + f i + h i) ord.reverse)
    (left : ∀ c, V x c = ((dec c).map f).getD 0)
    (bias : ∀ c, V y c = ((dec c).map g).getD 0)
    (right : ∀ c, -(V j c + V k c) = ((dec c).map h).getD 0) :
    Match sc r w M V x y j k X := by
  refine ⟨main,_,ord,dec,enc,ordOk,?_,small⟩
  intro c
  have t := right c
  cases z : dec c <;>
    simp only [combination,pairTerms,Int.one_mul,Int.neg_mul,Int.add_zero,left,bias,z,
      Option.map_some,Option.getD_some,Option.map_none,Option.getD_none] at * <;> omega

#print axioms assemble
#print axioms Match.flip
#print axioms Banks.branch
end WordRAM.Native.Mixed
