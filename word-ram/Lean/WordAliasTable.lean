import WordClockRoll
import WordAliasStage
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

namespace Virtual
open WordRAM.Alias (Registry)
variable {N:Nat} {L R:Nat→Nat}


def vector (V:Store) (L R:Nat→Nat) : Store := fun i c=>V (L i) c+V (R i) c
def prices (M:Nat→Int) (L R:Nat→Nat) := fun i=>M (L i)+M (R i)

def Table (H:File b) (X:Store) (Y:Nat→Int) (N r w K:Nat) : Prop :=
  ∃ V M L R m, X=vector V L R ∧ Y=prices M L R ∧ TripleTable H V M m r w K ∧
    Registry H.main L R N m ∧ Registry H.aux L R N m

theorem Table.env (p:Table H V M N r w K) {ρ:Env b}
    (br:atReg ρ .blocks r) (bw:atReg ρ .width w) :
    Table {H with env:=ρ} V M N r w K := by
  obtain ⟨v,t,l,h,m,pv,pt,y,a,d⟩:=p
  exact ⟨v,t,l,h,m,pv,pt,⟨br,bw,y.aux,y.main,y.norm,y.size⟩,a,d⟩

theorem Table.br (p:Table H V M N r w K) : atReg H.env .blocks r := by
  obtain ⟨_,_,_,_,_,_,_,y,_⟩:=p;exact y.br
theorem Table.bw (p:Table H V M N r w K) : atReg H.env .width w := by
  obtain ⟨_,_,_,_,_,_,_,y,_⟩:=p;exact y.bw

def args (a b c d:Adr) := Alias.expand id id (pairTerms a b c d)

theorem Table.quad {Xv:Store} {Yv:Nat→Int}
    (p : Table H Xv Yv N r w K)
    (left middle right last : Adr) (target : Nat)
    (first : fetch code σ = .prepare (args left middle right last))
    (second : fetch code (next σ) = .branch Alias.digitRow Alias.compareGram target)
    (ord : (WordRAM.order r w).filterMap dec=ls.reverse)
    (ai : Xv (labelAt σ left)=fill dec α)
    (aj : Xv (labelAt σ middle)=fill dec β)
    (ak : Xv (labelAt σ right)=fill dec γ)
    (al : Xv (labelAt σ last)=fill dec η)
    (e : Piece sc ls X (Yv (labelAt σ left)+Yv (labelAt σ middle)+ -Yv (labelAt σ right)+ -Yv (labelAt σ last))
        (fun i => α i+β i+ -γ i+ -η i))
    (sm : small32 (fun i => α i+β i+ -γ i+ -η i) ls.reverse)
    (active : ∀ i∈[left,middle,right,last],0<labelAt σ i ∧ labelAt σ i<N)
    (cap : Small b (8*K))
    (room : Room b 8 1 16 w) :
    ∃ q, Run C I code ⟨σ,H⟩
      (.step ⟨if X≤0 then go (next σ) target else next (next σ),
        setup σ H (args left middle right last)⟩) q ∧
      q ≤ 268+2427*r+209*w ∧ Table (setup σ H (args left middle right last)) Xv Yv N r w K := by
  obtain ⟨V,M,L,R,m,rfl,rfl,p,ma,au⟩:=p
  let op:Args:=pairTerms left middle right last
  let xs:Args:=Alias.expand id id op
  have legal:∀ x∈op,0<labelAt σ x.1 ∧ labelAt σ x.1<N ∧ x.2.natAbs≤1:=by
    simpa [op,pairTerms] using active
  have sk:Small b xs.length:=room.digitSum.down (show 8≤128 by decide)
  have sa:Small b 1:=sk.down (show 1≤8 by decide)
  have start:Tick C I code ⟨σ,H⟩ (.step ⟨next σ,setup σ H xs⟩) (setupCost xs+1):=by
    unfold Tick
    simp only [first]
    exact .prepare sk (by simp [args,pairTerms,Alias.expand,Fits];intro hn;subst b;exact (Nat.lt_irrefl 1) sa)
  obtain ⟨call,bl,dg⟩:=setup_ok (σ:=σ) (xs:=xs) sk p.br p.bw
  have updated:=p.kept σ xs
  let ys:=Alias.expand L R (resolve σ op)
  have primary:Eval (setup σ H xs).main (setup σ H xs).env Alias.digitRow
      (prices M L R (labelAt σ left)+prices M L R (labelAt σ middle)+
        -prices M L R (labelAt σ right)+ -prices M L R (labelAt σ last)) 204:=by
    have ok:Small b (ys.length*(1*K)):=by simpa [ys,op,pairTerms,Alias.expand,resolve] using cap
    have result:=Alias.digit_eval (xs:=ys) (r:=0) (d:=0) call.terms bl dg
      (ma.stage σ op sk (Nat.le_refl 4) legal) p.size ok updated.main
    rw [show (WordGram.row M ys).1=prices M L R (labelAt σ left)+prices M L R (labelAt σ middle)+
        -prices M L R (labelAt σ right)+ -prices M L R (labelAt σ last)
      by simp [WordGram.row,ys,op,prices,pairTerms,resolve,Alias.expand];omega] at result
    exact result
  obtain ⟨z,q,aux,_,sgn,fee⟩:=Alias.compare_ok (xs:=ys) call
    (au.stage σ op sk (Nat.le_refl 4) legal) updated.aux updated.norm room
  have matchRows (c:Coord):
      combination V ys c=fill dec (fun i=>α i+β i+ -γ i+ -η i) c:=by
    have i:=congrFun ai c;have j:=congrFun aj c;have k:=congrFun ak c;have l:=congrFun al c
    cases h:dec c <;> simp [ys,op,pairTerms,resolve,Alias.expand,combination,vector,fill,h] at i j k l ⊢ <;>omega
  rw [project_scan dec _ (fun i=>α i+β i+ -γ i+ -η i) _ matchRows,ord] at sgn
  have choose:=e.choice sm sgn
  have run:=Do.branch (C:=C) (I:=I) (σ:=next σ) (H:=setup σ H xs) (target:=target) primary aux
  unfold chosen at run
  simp only [choose] at run
  refine ⟨_,.more start (.one (p:=204+q+4) ?_),?_,V,M,L,R,m,rfl,rfl,updated,ma.keep σ xs sk,au.keep σ xs sk⟩
  · unfold Tick
    simp only [second]
    exact run
  change q≤4+r*2427+(4+w*209) at fee
  change 52+(204+q+4)≤_
  omega

#print axioms Table.quad
end Virtual
end WordRAM.Native



