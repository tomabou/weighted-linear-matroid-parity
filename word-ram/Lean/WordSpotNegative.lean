import WordClockPositive
import WordBiasSource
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

variable {K : Nat} {ls : List Nat} {X Y Z : ParityPrice.Lex P} {α β γ η : Nat→Int}

namespace Virtual
open WordRAM.Alias (Registry)
variable {N:Nat} {L R:Nat→Nat}


def negativeTerms {X:Type} (a b c d:X):WordGram.Terms X:=[(a,-1),(b,-1),(c,-1),(d,0)]

def reverse3 (a b c d:Adr) := Alias.expand id id (negativeTerms a b c d)

theorem Table.subThree {Xv:Store} {Yv:Nat→Int}
    (p : Table H Xv Yv N r w K)
    (left middle right last : Adr) (target : Nat)
    (first : fetch code σ = .prepare (reverse3 left middle right last))
    (second : fetch code (next σ) = .branch Alias.digitRow Alias.compareGram target)
    (ord : (WordRAM.order r w).filterMap dec=ls.reverse)
    (ai : Xv (labelAt σ left)=fill dec α)
    (aj : Xv (labelAt σ middle)=fill dec β)
    (ak : Xv (labelAt σ right)=fill dec γ)
    (al : Xv (labelAt σ last)=fill dec η)
    (e : Piece sc ls X (-(Yv (labelAt σ left)+Yv (labelAt σ middle)+Yv (labelAt σ right)))
        (fun i => -(α i+β i+γ i)))
    (sm : small32 (fun i => -(α i+β i+γ i)) ls.reverse)
    (active : ∀ i∈[left,middle,right,last],0<labelAt σ i ∧ labelAt σ i<N)
    (cap : Small b (8*K))
    (room : Room b 8 1 16 w) :
    ∃ q, Run C I code ⟨σ,H⟩
      (.step ⟨if X≤0 then go (next σ) target else next (next σ),
        setup σ H (reverse3 left middle right last)⟩) q ∧
      q ≤ 268+2427*r+209*w ∧ Table (setup σ H (reverse3 left middle right last)) Xv Yv N r w K := by
  obtain ⟨V,M,L,R,m,rfl,rfl,p,ma,au⟩:=p
  let op:Args:=negativeTerms left middle right last
  let xs:Args:=Alias.expand id id op
  have legal:∀ x∈op,0<labelAt σ x.1 ∧ labelAt σ x.1<N ∧ x.2.natAbs≤1:=by
    simpa [op,negativeTerms] using active
  have sk:Small b xs.length:=room.digitSum.down (show 8≤128 by decide)
  have sa:Small b 1:=sk.down (show 1≤8 by decide)
  have start:Tick C I code ⟨σ,H⟩ (.step ⟨next σ,setup σ H xs⟩) (setupCost xs+1):=by
    unfold Tick
    simp only [first]
    exact .prepare sk (by simp [reverse3,negativeTerms,Alias.expand,Fits];intro hn;subst b;exact (Nat.lt_irrefl 1) sa)
  obtain ⟨call,bl,dg⟩:=setup_ok (σ:=σ) (xs:=xs) sk p.br p.bw
  have updated:=p.kept σ xs
  let ys:=Alias.expand L R (resolve σ op)
  have primary:Eval (setup σ H xs).main (setup σ H xs).env Alias.digitRow
      (-(prices M L R (labelAt σ left)+prices M L R (labelAt σ middle)+
        prices M L R (labelAt σ right))) 204:=by
    have ok:Small b (ys.length*(1*K)):=by simpa [ys,op,negativeTerms,Alias.expand,resolve] using cap
    have result:=Alias.digit_eval (xs:=ys) (r:=0) (d:=0) call.terms bl dg
      (ma.stage σ op sk (Nat.le_refl 4) legal) p.size ok updated.main
    rw [show (WordGram.row M ys).1= -(prices M L R (labelAt σ left)+prices M L R (labelAt σ middle)+
        prices M L R (labelAt σ right))
      by simp [WordGram.row,ys,op,prices,negativeTerms,resolve,Alias.expand];omega] at result
    exact result
  obtain ⟨z,q,aux,_,sgn,fee⟩:=Alias.compare_ok (xs:=ys) call
    (au.stage σ op sk (Nat.le_refl 4) legal) updated.aux updated.norm room
  have matchRows (c:Coord):
      combination V ys c=fill dec (fun i=>-(α i+β i+γ i)) c:=by
    have i:=congrFun ai c;have j:=congrFun aj c;have k:=congrFun ak c;have l:=congrFun al c
    cases h:dec c <;> simp [ys,op,negativeTerms,resolve,Alias.expand,combination,vector,fill,h] at i j k l ⊢ <;>omega
  rw [project_scan dec _ (fun i=>-(α i+β i+γ i)) _ matchRows,ord] at sgn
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

#print axioms Table.subThree
end Virtual
namespace Alarm
variable {L R:ParityPrice.Lex P}

theorem Quote.reverseOrigin (q : Quote sc u a X L R)
    (p : Virtual.Table H V M m r w K)
    (left middle right : Adr) (target : Nat)
    (fst : fetch code σ = .prepare (Virtual.reverse3 left middle right right))
    (snd : fetch code (next σ) = .branch Alias.digitRow Alias.compareGram target)
    (ord : (WordRAM.order r w).filterMap dec=(Ground u).reverse)
    (ok : ∀ c n,dec c=some n → n∈Ground u)
    (ai : Label sc (Ground u) V M dec m (labelAt σ left) L)
    (aj : Label sc (Ground u) V M dec m (labelAt σ middle) R)
    (focus : Bias.Focused sc u a V M dec m (labelAt σ right))
    (live:0<labelAt σ right)
    (max : Small b (8*K))
    (room : Room b 8 1 16 w) :
    ∃ q, Run C I code ⟨σ,H⟩
      (.step ⟨if -WordClockMin.o a≤X then go (next σ) target else next (next σ),
        setup σ H (Virtual.reverse3 left middle right right)⟩) q ∧
      q ≤ 268+2427*r+209*w ∧ Virtual.Table (setup σ H (Virtual.reverse3 left middle right right)) V M m r w K := by
  obtain ⟨_,_,li,lj,s⟩ := q.read ai.toResident aj.toResident ok
  obtain ⟨β,piece,lk,sm⟩:=focus.value
  have rule:-WordClockMin.o a≤X ↔ -(X+WordClockMin.o a)≤0:=by grind only
  simp only [rule]
  refine p.subThree (sc:=sc) left middle right right target fst snd ord li lj lk lk (s.amount.add piece).neg
    ?_ ?_ max room
  · intro i _
    have:=s.centered i
    have:=sm i
    dsimp only
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self]
  rintro i (rfl|rfl|rfl)
  · exact ⟨ai.pos,ai.live⟩
  · exact ⟨aj.pos,aj.live⟩
  · exact ⟨live,focus.live⟩

#print axioms Quote.reverseOrigin
end Alarm
end WordRAM.Native
