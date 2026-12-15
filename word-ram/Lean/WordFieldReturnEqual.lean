import WordClockQuad
namespace WordRAM.Native
open Ordinary WordGram ParityCode ParityPrice Lean.Grind WordPairMachine
  WordForest25 ForestLine.Executable WordRelative WordRelative.Signed
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative.Source WordRadixTrace WordTags 
open PortController (grand)
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}


variable {K : Nat} {ls : List Nat} {X Y Z : ParityPrice.Lex P} {α β γ : Nat→Int}

private theorem negScan (u : Nat→Int) (s : List Nat) (x : Int)
    (scan : sign x=lexSign u s):sign (-x)=lexSign (fun i => -u i) s:=by
  induction s with
  | nil=>simp only [sign,lexSign] at *;grind
  | cons a s ih=>
    by_cases e:u a=0
    · simp only [lexSign,e,ite_true] at scan
      simpa [lexSign,e] using ih scan
    simp only [lexSign,sign] at scan ⊢
    grind

theorem Piece.coincident {a z : Int} (p : Piece sc ls X a α)
    (sm : small32 α ls.reverse)
    (sig : sign z=lexSign α ls.reverse) :
    a=0 ∧ z=0 ↔ X=0 := by
  have pos:=p.choice sm sig
  have neg:=p.neg.choice (by intro i hi;have :=sm i hi;dsimp;omega) (negScan _ _ z sig)
  grind

def nzBit (e:Expr):Expr:=.test e .zero (.reg .labels)
def nzValue (a:Int):Int:=if a=0 then 0 else 1
theorem nzRead {h:Mem b} {ρ:Env b} {e:Expr} {a:Int} {t:Nat} (one:atReg ρ .labels 1)
    (ev:Eval h ρ e a t): Eval h ρ (nzBit e) (nzValue a) (t+2):=by
  unfold nzValue
  split
  next z=>rw [z] at ev;exact .yes ev .zero
  next z=>exact .no ev z (var_read one)

theorem nzChoice (a z:Int):
    nzValue a < 0 ∨ nzValue a=0 ∧ nzValue z≤0 ↔ a=0 ∧ z=0:=by
  unfold nzValue
  by_cases p:a=0 <;> by_cases q:z=0 <;> simp [p,q]

theorem TripleTable.equal (p : TripleTable H V M m r w K)
    (one : atReg H.env .labels 1)
    (left middle right : Adr) (target : Nat)
    (first : fetch code σ = .prepare (triple left middle right))
    (second : fetch code (next σ) = .branch (nzBit digitRow) (nzBit compareGram) target)
    (ord : (WordRAM.order r w).filterMap dec=ls.reverse)
    (ai : V (labelAt σ left)=fill dec α)
    (aj : V (labelAt σ middle)=fill dec β)
    (ak : V (labelAt σ right)=fill dec γ)
    (e : Piece sc ls X (M (labelAt σ left)+M (labelAt σ middle)+M (labelAt σ right))
        (fun i => α i+β i+γ i))
    (sm : small32 (fun i => α i+β i+γ i) ls.reverse)
    (active : ∀ i∈[left,middle,right],labelAt σ i<m)
    (cap : Small b (3*K))
    (room : Room b 3 1 16 w) :
    ∃ q, Run C I code ⟨σ,H⟩
      (.step ⟨if X=0 then go (next σ) target else next (next σ),
        setup σ H (triple left middle right)⟩) q ∧
      q ≤ 93+233*r+60*w ∧ TripleTable (setup σ H (triple left middle right)) V M m r w K := by
  let xs : Args := triple left middle right
  have legal : ∀ e ∈ xs, labelAt σ e.1 < m ∧ e.2.natAbs ≤ 1 := by
    simpa [xs,triple] using active
  have sk : Small b xs.length := room.digitSum.down (show 3≤48 by decide)
  have sa : Small b 1 := sk.down (show 1≤3 by decide)
  have start : Tick C I code ⟨σ,H⟩ (.step ⟨next σ,setup σ H xs⟩) (setupCost xs+1) := by
    unfold Tick
    simp only [first]
    exact .prepare sk (fun e he => sa.down (legal e he).2)
  obtain ⟨call,bl,dg⟩ := setup_ok (σ:=σ) (xs:=xs) sk p.br p.bw
  have updated := p.kept σ xs
  let ys := triple (labelAt σ left) (labelAt σ middle) (labelAt σ right)
  have primary : Eval (setup σ H xs).main (setup σ H xs).env digitRow
      (M (labelAt σ left)+M (labelAt σ middle)+M (labelAt σ right)) 55 := by
    have ok : Small b (ys.length*(1*K)) := by simpa [ys,triple] using cap
    have result := digit_eval (xs:=ys) (r:=0) (d:=0) call.terms bl dg
      (staged H.main xs sk sa legal) p.size ok updated.main
    rw [show (WordGram.row M ys).1=M (labelAt σ left)+M (labelAt σ middle)+M (labelAt σ right)
      by simp only [WordGram.row,ys,triple];omega] at result
    exact result
  obtain ⟨z,q,aux,_,sgn,fee⟩ := WordRAM.compare_ok (xs:=ys) call
    (staged H.aux xs sk sa legal) updated.aux updated.norm room
  have matchRows (c : Coord) :
      combination V ys c=fill dec (fun i=>α i+β i+γ i) c := by
    cases eq : dec c <;> simp [ys,triple,combination,ai,aj,ak,fill,eq]
    omega
  rw [project_scan dec _ (fun i=>α i+β i+γ i) _ matchRows,ord] at sgn
  have choose := e.coincident sm sgn
  have keptOne:atReg (setup σ H xs).env .labels 1:=one
  have run := Do.branch (C:=C) (I:=I) (σ:=next σ) (H:=setup σ H xs) (target:=target)
    (nzRead keptOne primary) (nzRead keptOne aux)
  unfold chosen at run
  simp only [nzChoice,choose] at run
  refine ⟨_,.more start (.one (p:=55+2+(q+2)+4) ?_),?_,updated⟩
  · unfold Tick
    simp only [second]
    exact run
  change q ≤ 4+r*233+(4+w*60) at fee
  change 22+(55+2+(q+2)+4)≤_
  omega


#print axioms TripleTable.equal
end WordRAM.Native

