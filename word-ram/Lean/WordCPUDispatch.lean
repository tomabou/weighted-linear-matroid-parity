import WordCPUStage
import WordPairWidth

namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable

variable {b f m r w u : Nat} {F : Type} [Field F] [DecidableEq F]
  {H : File b} {σ : State b f}

def pairCode (x y j k : Adr) (target : Nat) : List Code :=
  [.prepare (pairTerms x y j k),.branch digitRow compareGram target]

theorem setup_ok {xs : Args} (sk : Small b xs.length)
    (br : atReg H.env .blocks r) (bw : atReg H.env .width w) :
    Call (setup σ H xs).env xs.length r w ∧
    atReg (setup σ H xs).env .blk 0 ∧ atReg (setup σ H xs).env .dig 0 := by
  have hz := fits_zero (b := b)
  simp only [setup,atReg,bind] at *
  constructor
  · constructor
    · simp [atReg,bind,decode (nat_fits sk)]
    · simpa [atReg,bind] using br
    simpa [atReg,bind] using bw
  simp [decode hz]

theorem primary_eval {M : Nat → Int} {h : Mem b} {ρ : Env b}
    {x y j k : Nat} (call : Call ρ 4 r w)
    (bl : atReg ρ .blk 0) (dg : atReg ρ .dig 0)
    (pack : Packed h m 1 (pairTerms x y j k))
    (main : ∀ l < m, get h .digit 0 l 0 = M l)
    (bound : ∀ l, (M l).natAbs ≤ u) (room : Small b (4*u)) :
    Eval h ρ digitRow (M x + M y - (M j + M k)) 72 := by
  have cap : Small b ((pairTerms x y j k).length*(1*u)) := by simpa [pairTerms] using room
  have out := digit_eval (xs := pairTerms x y j k) call.terms
    (r := 0) (d := 0) bl dg pack bound cap main
  have eq : (WordGram.row M (pairTerms x y j k)).1 = M x + M y - (M j + M k) := by
    simp only [WordGram.row,pairTerms]
    omega
  rw [eq] at out
  exact out

omit [Field F] [DecidableEq F] in
theorem choice (p z : Int) : p < 0 ∨ p = 0 ∧ z ≤ 0 ↔
    p ≤ 0 ∧ (0 ≤ p → sign z ≠ .gt) := by
  have e : sign z ≠ .gt ↔ z ≤ 0 := by
    unfold sign
    split
    · simp_all
    split <;> simp <;> omega
  rw [e]
  omega

variable {P : Type} [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P] {sc : Scalars P} {s : Book P}

/-- A scaled integer on the main bank for each live sender. The same
positive scale is used throughout a comparison. -/
def Ordered (α : WordSize.Axis P) :=
  ∀ {x y : P} {i j : Int}, α.R x i → α.R y j → (x ≤ y ↔ i ≤ j)

def mainAt (s : Book P) (names : Nat → s.Sender) (i : Nat) :=
  (s.g.h (names i).val).main

abbrev win (s : Book P) (names : Nat → s.Sender) (x y j k : Nat) :=
  s.g.h (names x).val + s.g.h (names y).val ≤ s.g.h (names j).val + s.g.h (names k).val

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem decide_pair {names : Nat → s.Sender} {M : Nat → Int}
    (x y j k : Nat) {α : WordSize.Axis P} (order : Ordered α)
    (rel : ∀ i, α.R (mainAt s names i) (M i))
    (z : Int) (correct : win s names x y j k ↔
       (s.g.h (names x).val + s.g.h (names y).val).main ≤
         (s.g.h (names j).val + s.g.h (names k).val).main ∧
       ((s.g.h (names j).val + s.g.h (names k).val).main ≤
         (s.g.h (names x).val + s.g.h (names y).val).main → sign z ≠ .gt)) :
    let p := M x+M y-(M j+M k)
    p < 0 ∨ p = 0 ∧ z ≤ 0 ↔ win s names x y j k := by
  dsimp only
  rw [choice,correct]
  have l := α.add (rel x) (rel y)
  have r := α.add (rel j) (rel k)
  change _ ↔ mainAt s names x + mainAt s names y ≤ mainAt s names j + mainAt s names k ∧
    (mainAt s names j + mainAt s names k ≤ mainAt s names x + mainAt s names y → _)
  rw [order l r,order r l]
  have e : M x + M y - (M j + M k) ≤ 0 ↔ M x + M y ≤ M j + M k := by omega
  have d : 0 ≤ M x + M y - (M j + M k) ↔ M j + M k ≤ M x + M y := by omega
  rw [e,d]

/-- Two physical instructions at the current program counter. The proof
does not presuppose an operand tape or a comparison result. The ordered
sender catalogues and represented permanent rows are preconditions. -/
theorem branch_pair (C : Codec F f) (I : InputROM b f) (code : List Code)
    (x y j k : Adr) (target : Nat)
    (first : fetch code σ = .prepare (pairTerms x y j k))
    (second : fetch code (next σ) = .branch digitRow compareGram target)
    (cat : s.Catalogue sc) (names : Nat → s.Sender) (dec : Coord → Option Nat)
    (ord : (WordRAM.order r w).filterMap dec = s.ls.reverse)
    (br : atReg H.env .blocks r) (bw : atReg H.env .width w)
    (tab : Table H.aux (centered cat names dec) m r w)
    (M : Nat → Int) (α : WordSize.Axis P) (order : Ordered α)
    (rel : ∀ i, α.R (mainAt s names i) (M i))
    (main : ∀ l < m, get H.main .digit 0 l 0 = M l)
    (bound : ∀ l, (M l).natAbs ≤ u) (cap : Small b (4*u))
    (active : ∀ i ∈ [x,y,j,k], labelAt σ i < m)
    (sk : Small b 4) (room : Room b 4 1 4 w)
    [DecidableLE P] :
    ∃ p, Run C I code ⟨σ,H⟩
      (.step ⟨if win s names (labelAt σ x) (labelAt σ y) (labelAt σ j) (labelAt σ k)
          then go (next σ) target else next (next σ), setup σ H (pairTerms x y j k)⟩) p ∧
      p ≤ 112 + 387*r + 77*w := by
  classical
  let xs : Args := pairTerms x y j k
  have legal : ∀ e ∈ xs, labelAt σ e.1 < m ∧ e.2.natAbs ≤ 1 := by
    simpa [xs,pairTerms] using active
  have sa : Small b 1 := sk.down (by decide)
  have start : Tick C I code ⟨σ,H⟩ (.step ⟨next σ,setup σ H xs⟩) (setupCost xs+1) := by
    unfold Tick
    simp only [first]
    exact .prepare sk (fun e he => sa.down (legal e he).2)
  obtain ⟨call,bl,dg⟩ := setup_ok (σ := σ) (xs := xs) sk br bw
  have pr := primary_eval (x := labelAt σ x) (y := labelAt σ y)
    (j := labelAt σ j) (k := labelAt σ k) call bl dg
    (staged H.main xs sk sa legal)
    (fun l il => (stage_data σ H.main xs (.inr rfl) 0 l 0).trans (main l il)) bound cap
  obtain ⟨z,p,aux,_,fee,correct⟩ := compare_correct cat names dec ord
    (labelAt σ x) (labelAt σ y) (labelAt σ j) (labelAt σ k)
    call (staged H.aux xs sk sa legal) (stage_table σ xs tab) room
  have eq := decide_pair _ _ _ _ order rel z correct
  have run := Do.branch (C := C) (I := I) (σ := next σ) (H := setup σ H xs)
    (target := target) pr aux
  unfold chosen at run
  simp only [eq] at run
  refine ⟨_,.more start (.one (p := 72+p+4) ?_),?_⟩
  · unfold Tick
    simp only [second]
    exact run
  rw [WordPairWidth.exact_charge] at fee
  change 28 + (72+p+4) ≤ _
  omega

#print axioms branch_pair
end WordRAM.Native
