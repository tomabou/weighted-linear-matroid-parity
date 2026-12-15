import WordAliasTable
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
  {ok : Rotor.Ready sc u a} {A B D G : Int} {bill : Bill}
  {post : Sheet F P} {K : Nat}




structure Label (sc:Scalars P) (ls:List Nat) (V:Store) (M:Nat→Int)
    (dec:Coord→Option Nat) (m i:Nat) (X:Lex P) : Prop extends Resident sc ls V M dec m i X where
  pos:0<i

theorem Stamp.aliased (q : Stamp (u:=u) sc a X A B α β)
    (z : Stamp (u:=u) sc a Y D G γ η)
     (p : Virtual.Table H V M m r w K)
    (left middle right last : Adr) (target : Nat)
    (fst : fetch code σ = .prepare (Virtual.args left middle right last))
    (snd : fetch code (next σ) = .branch Alias.digitRow Alias.compareGram target)
    (ord : (WordRAM.order r w).filterMap dec=(List.range (grand u)).reverse)
    (ai : V (labelAt σ left)=fill dec α ∧ M (labelAt σ left)=A)
    (aj : V (labelAt σ middle)=fill dec β ∧ M (labelAt σ middle)=B)
    (ak : V (labelAt σ right)=fill dec γ ∧ M (labelAt σ right)=D)
    (al : V (labelAt σ last)=fill dec η ∧ M (labelAt σ last)=G)
    (active : ∀ i∈[left,middle,right,last],0<labelAt σ i ∧ labelAt σ i<m)
    (max : Small b (8*K))
    (room : Room b 8 1 16 w) :
    ∃ q, Run C I code ⟨σ,H⟩
      (.step ⟨if X≤Y then go (next σ) target else next (next σ),
        setup σ H (Virtual.args left middle right last)⟩) q ∧
      q ≤ 268+2427*r+209*w ∧ Virtual.Table (setup σ H (Virtual.args left middle right last)) V M m r w K := by
  have test : X≤Y ↔ X+ -Y ≤ 0 := by grind only
  simp only [test]
  refine p.quad (sc:=sc) left middle right last target fst snd ord ai.1 aj.1 ak.1 al.1 ?_ ?_ active max room
  · have l := q.amount.add z.amount.neg
    rw [ai.2,aj.2,ak.2,al.2,show A+B+ -D+ -G=A+B+ -(D+G) by omega]
    rw [show (fun i => α i+β i+ -γ i+ -η i)=(fun i => α i+β i+ -(γ i+η i))
      by funext i;omega]
    exact l
  intro l _
  have := q.centered l;have := z.centered l;dsimp only;omega

theorem Quote.aliased (q : Quote sc u a X L R)
    {U V' : Lex P} (z : Quote sc u a Y U V')
    (p : Virtual.Table H V M m r w K)
    (left middle right last : Adr) (target : Nat)
    (fst : fetch code σ = .prepare (Virtual.args left middle right last))
    (snd : fetch code (next σ) = .branch Alias.digitRow Alias.compareGram target)
    (ord : (WordRAM.order r w).filterMap dec=(Ground u).reverse)
    (ok : ∀ c n,dec c=some n → n∈Ground u)
    (ai : Label sc (Ground u) V M dec m (labelAt σ left) L)
    (aj : Label sc (Ground u) V M dec m (labelAt σ middle) R)
    (ak : Label sc (Ground u) V M dec m (labelAt σ right) U)
    (al : Label sc (Ground u) V M dec m (labelAt σ last) V')
    (max : Small b (8*K))
    (room : Room b 8 1 16 w) :
    ∃ q, Run C I code ⟨σ,H⟩
      (.step ⟨if X≤Y then go (next σ) target else next (next σ),
        setup σ H (Virtual.args left middle right last)⟩) q ∧
      q ≤ 268+2427*r+209*w ∧ Virtual.Table (setup σ H (Virtual.args left middle right last)) V M m r w K := by
  obtain ⟨_,_,li,lj,s⟩ := q.read ai.toResident aj.toResident ok
  obtain ⟨_,_,lk,ll,t⟩ := z.read ak.toResident al.toResident ok
  refine s.aliased t p left middle right last target fst snd ord ⟨li,rfl⟩ ⟨lj,rfl⟩
    ⟨lk,rfl⟩ ⟨ll,rfl⟩ ?_ max room
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro i (rfl|rfl|rfl|rfl)
  · exact ⟨ai.pos,ai.live⟩
  · exact ⟨aj.pos,aj.live⟩
  · exact ⟨ak.pos,ak.live⟩
  · exact ⟨al.pos,al.live⟩


#print axioms Quote.aliased
end Alarm
end WordRAM.Native

