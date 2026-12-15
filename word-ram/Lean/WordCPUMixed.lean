import WordSenderFocus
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

def triple {α : Type} (a b c : α) : Terms α := [(a,1),(b,1),(c,1)]

def fill (dec : Coord→Option Nat) (row : Nat→Int) (c : Coord) :=
  ((dec c).map row).getD 0

/-- A represented price contribution. Each row matches the same
base-32 ground labels and the same doubled-primary integer scale. -/
structure Piece (sc : Scalars P) (ls : List Nat) (v : Lex P) (z : Int) (row : Nat→Int) : Prop where
  aux : Tagged sc ls v row
  main : (WordSize.Axis.scalar sc).R v.main z

structure TripleTable (H : File b) (V : Store) (M : Nat→Int) (m r w K : Nat) : Prop where
  br : atReg H.env .blocks r
  bw : atReg H.env .width w
  aux : WordRAM.Table H.aux V m r w
  main : ∀ l < m,get H.main .digit 0 l 0=M l
  norm : ∀ i d,(V i d).natAbs ≤ 16
  size : ∀ i,(M i).natAbs ≤ K

variable {K : Nat} {ls : List Nat} {X Y Z : Lex P} {α β γ : Nat→Int}

theorem TripleTable.kept (p : TripleTable H V M m r w K) (σ : State b f) (xs : Args) :
    TripleTable (setup σ H xs) V M m r w K := by
  refine ⟨?_,?_,stage_table σ xs p.aux,?_,p.norm,p.size⟩
  · simpa [setup,atReg,bind] using p.br
  · simpa [setup,atReg,bind] using p.bw
  intro i mi
  simp only [setup,stage_data _ _ _ (.inr rfl)]
  exact p.main i mi

theorem Piece.add {a b : Int} (p : Piece sc ls X a α) (q : Piece sc ls Y b β) :
    Piece sc ls (X+Y) (a+b) (fun i => α i+β i) := by
  have h := joined p.aux q.aux
  rw [show X+X+(Y+Y)=X+Y+(X+Y) by grind only] at h
  exact ⟨h,(WordSize.Axis.scalar sc).add p.main q.main⟩

theorem Piece.choice {a z : Int} (p : Piece sc ls X a α)
    (sm : small32 α ls.reverse)
    (sig : sign z=lexSign α ls.reverse) :
    a<0 ∨ a=0 ∧ z≤0 ↔ X≤0 := by
  have aux := aux_nonpos p.aux
  have nz : X.aux≤0 ↔ z≤0 := by
    rw [←sign32_ne_gt]
    change (_ ↔ sign z ≠ .gt)
    rw [sig,radix_agrees _ _ sm,horner_reverse,sign32_ne_gt,←aux]
    change _ ↔ X.aux+X.aux≤0
    grind
  have lt := WordSize.Axis.ordered p.main (WordSize.Axis.scalar sc).zero
  have ge := WordSize.Axis.ordered (WordSize.Axis.scalar sc).zero p.main
  rw [ParityPrice.compare]
  change _ ↔ X.main≤0 ∧ (0≤X.main → X.aux≤0)
  rw [nz,lt,ge]
  omega

theorem TripleTable.branch (p : TripleTable H V M m r w K)
    (left middle right : Adr) (target : Nat)
    (first : fetch code σ = .prepare (triple left middle right))
    (second : fetch code (next σ) = .branch digitRow compareGram target)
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
      (.step ⟨if X≤0 then go (next σ) target else next (next σ),
        setup σ H (triple left middle right)⟩) q ∧
      q ≤ 89+233*r+60*w ∧ TripleTable (setup σ H (triple left middle right)) V M m r w K := by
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
  have choose := e.choice sm sgn
  have run := Do.branch (C:=C) (I:=I) (σ:=next σ) (H:=setup σ H xs) (target:=target)
    primary aux
  unfold chosen at run
  simp only [choose] at run
  refine ⟨_,.more start (.one (p:=55+q+4) ?_),?_,updated⟩
  · unfold Tick
    simp only [second]
    exact run
  change q ≤ 4+r*233+(4+w*60) at fee
  change 22+(55+q+4)≤_
  omega

noncomputable def activeDigit (h : Enabled T sc u a) (x : a.line.desk.s.Sender) (l : Nat) :=
  h.catalogue.tree.digit x l + h.catalogue.tree.digit x l

structure Mixed (h : Enabled T sc u a) (x : a.line.desk.s.Sender) (j : Nat)
    (o y : Nat→Int) : Prop where
  home : Tagged sc a.line.desk.s.ls a.line.desk.s.origin o
  cold : Tagged sc a.line.desk.s.ls (a.line.desk.s.g.h j) y
  angle : ∀ l, -14≤o l+mid a.line.desk.shelf.B l ∧ o l+mid a.line.desk.shelf.B l≤14
  small : ∀ l, -12≤y l ∧ y l≤12

theorem Enabled.mixed (h : Enabled T sc u a) (x : a.line.desk.s.Sender)
    (m : j∈a.line.desk.shelf.axes) (idle : a.line.desk.s.g.role j=.idle) :
    ∃ o y,Mixed h x j o y := by
  obtain ⟨o,p,b⟩ := WordRelative.Signed.focus h.big h.even h.legal h.reached
  obtain ⟨y,q,c⟩ := WordRelative.Signed.exposed h.big h.even h.legal h.reached m idle
  have labs := h.reached.authorized.1.state.folios.correspon.labels
  exact ⟨o,y,by rw [labs];exact p,by rw [labs];exact q,b,c⟩

theorem Mixed.zeroSum (z : Mixed h x j o y) :
    let d := fun i => o i+activeDigit h x i+y i
    Tagged sc a.line.desk.s.ls (a.line.desk.s.g.h x.val+a.line.desk.s.g.h j) d ∧
    (∀ l, -28≤d l ∧ d l≤28) ∧
    (∀ l,(o l).natAbs≤16 ∧ (activeDigit h x l).natAbs≤4 ∧ (y l).natAbs≤12) := by
  have v := h.reached.authorized.1.state.toRoundInvariant
  obtain ⟨p,_,_⟩ := WordRelative.Signed.mixed v x j o y z.home z.cold
    (fun l => by have := z.angle l;omega) (fun l => by have := z.small l;omega)
  refine ⟨p,?_,?_⟩
  · intro l
    have r := common v x l
    change near _ _ (h.catalogue.tree.digit x l) at r
    have := z.angle l
    have := z.small l
    unfold near at r
    dsimp only [activeDigit]
    omega
  intro l
  have := z.angle l
  have := center a.line.desk.shelf.B l
  have := z.small l
  have := h.catalogue.tree.bounded x l
  unfold activeDigit
  omega

theorem Mixed.branch (z : Mixed h x j o y) (p : TripleTable H V M m r w K)
    (left middle right : Adr) (target : Nat)
    (first : fetch code σ = .prepare (triple left middle right))
    (second : fetch code (next σ) = .branch digitRow compareGram target)
    (ord : (WordRAM.order r w).filterMap dec=a.line.desk.s.ls.reverse)
    (ai : V (labelAt σ left)=fill dec o)
    (aj : V (labelAt σ middle)=fill dec (activeDigit h x))
    (ak : V (labelAt σ right)=fill dec y)
    (pi : (WordSize.Axis.scalar sc).R a.line.desk.s.origin.main (M (labelAt σ left)))
    (pj : (WordSize.Axis.scalar sc).R ((a.line.desk.s.g.h x.val).main-a.line.desk.s.origin.main)
      (M (labelAt σ middle)))
    (pk : (WordSize.Axis.scalar sc).R (a.line.desk.s.g.h j).main (M (labelAt σ right)))
    (active : ∀ i∈[left,middle,right],labelAt σ i<m)
    (cap : Small b (3*K))
    (room : Room b 3 1 16 w) :
    ∃ q, Run C I code ⟨σ,H⟩
      (.step ⟨if a.line.desk.s.g.h x.val+a.line.desk.s.g.h j≤0
        then go (next σ) target else next (next σ),
        setup σ H (triple left middle right)⟩) q ∧
      q ≤ 89+233*r+60*w ∧ TripleTable (setup σ H (triple left middle right)) V M m r w K := by
  obtain ⟨aux,narrow,_⟩ := z.zeroSum
  refine p.branch left middle right target first second ord ai aj ak ⟨aux,?_⟩
    (fun i _=>by have := narrow i;omega) active cap room
  let ax := WordSize.Axis.scalar sc
  have e := ax.add (ax.add pi pj) pk
  rw [show a.line.desk.s.origin.main+((a.line.desk.s.g.h x.val).main-a.line.desk.s.origin.main)=
    (a.line.desk.s.g.h x.val).main by grind] at e
  exact e

#print axioms Enabled.mixed
#print axioms Mixed.branch
#print axioms Mixed.zeroSum
end WordRAM.Native
