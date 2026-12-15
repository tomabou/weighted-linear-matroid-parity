import WordFieldBirthMode
import WordFieldSeedJoint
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



namespace Bias
open Alarm (bias halfTag Label Ground)
open Stitch (putAt before Resident)
open Linear (Rule RoomFor)
open WordClockMin (hgt role)
open WordSize (mainAxis maxPrice)
open WordBootAuxCPU (atPC)
open WordOrbit.Address (axes)
open Low32.Salary (parent)
open Reopen (tip)
variable {K n d : Nat} {D : File b}
  {post' : Sheet F P} {ok : Ready sc u a} {G E:PortLedger.Record} {bill:Bill}

namespace Account
variable {V':Store} {M':Nat→Int} {U:File b} {loss:Option Nat} {gate:Option (Stamp.Birth F P)}
  {todo:List Nat} {X:ParityPrice.Lex P}

namespace Rise
open Raw.Birth (Packet leftPrice rightPrice)
open Centers (Row)
variable {z old:Sheet F P} {d₀ sender:Nat} {g:Bool}

structure Rows (sc:Scalars P) (u:Input F P) (a:Sheet F P) (x:a.line.desk.s.Sender)
    (V:Store) (M:Nat→Int) (dec:Coord→Option Nat) (m i j k d:Nat):Prop where
  good:i<m ∧ j<m ∧ k<m ∧ d<m
  value:∃α,Piece sc (Ground u) (bias a x) (M i+ -M j+ -M k+ -M d+ -M d) α ∧
    (∀l∈Ground u,-24≤α l ∧ α l≤24) ∧
    ∀c,V i c+ -V j c+ -V k c+ -V d c+ -V d c=fill dec α c

theorem aligned (p:Packet sc u z old a x.val sender g)
    (sharp:Tiny sc u 4 (WordSize.now a) ∨ Tiny sc u 4 (Raw.offset old sender+WordSize.now a))
    (l:Resident sc (Ground u) V M dec m i (leftPrice z x.val g))
    (q:Resident sc (Ground u) V M dec m j (rightPrice z sender g))
    (s:Resident sc (Ground u) V M dec m k (Raw.offset old sender))
    (f:Focused sc u a V M dec m d)
    (cover:WordRoll.Covers dec (grand u)):
    Rows sc u a x V M dec m i j k d:=by
  obtain ⟨L,bL,eL,cL⟩:=(show Row _ _ _ _ _ _ _ _ _ from ⟨l,p.p⟩).physical (by decide) cover
  obtain ⟨R,bR,eR,cR⟩:=(show Row _ _ _ _ _ _ _ _ _ from ⟨q,p.q⟩).physical (by decide) cover
  obtain ⟨S,bS,eS,cS⟩:=(show Row _ _ _ _ _ _ _ _ _ from ⟨s,p.h⟩).physical (by decide) cover
  obtain ⟨O,bO,eO,cO⟩:=f.value
  obtain ⟨o',to',co'⟩:=p.o
  obtain ⟨sub,tq,cq⟩:=p.sub
  obtain ⟨cost,tc,cc⟩:=p.t
  have o:∀l∈Ground u,O l=o' l:=WordRoll.squeeze bO.aux to' (fun l _=>by
    have:=center a.line.desk.shelf.B l;have:=cO l;have:=co' l;omega)
  have subtag := (bL.add bR.neg).aux
  rw [show leftPrice z x.val g+ -rightPrice z sender g=
    leftPrice z x.val g-rightPrice z sender g by grind only] at subtag
  have eq:=WordRoll.squeeze subtag tq (fun l _=>by have:=cL l;have:=cR l;have:=cq l;omega)
  have eq' :=WordRoll.squeeze (bS.add bO).aux tc (fun l ml=>by
    have:=o l ml;have:=co' l;have:=cS l;have:=cc l;omega)
  have sum:=(((bL.add bR.neg).add bS.neg).add bO.neg).add bO.neg
  have pay:=p.fee
  change bias a x=leftPrice z x.val g-rightPrice z sender g-Raw.offset old sender-
    WordClockMin.o a-WordClockMin.o a at pay
  rw [show leftPrice z x.val g+ -rightPrice z sender g+ -Raw.offset old sender+
      -WordClockMin.o a+ -WordClockMin.o a=bias a x by grind only] at sum
  refine ⟨⟨l.live,q.live,s.live,f.live⟩,_,sum,?_,?_⟩
  · intro t mt
    have:=o t mt;have:=co' t;have:=eq t mt;have:=eq' t mt;have:=cq t;have:=cc t
    rcases sharp with ⟨f,b,sm⟩|⟨f,b,sm⟩
    · have:=WordRoll.squeeze to' b (fun k _=>by have:=sm k;have:=co' k;omega) t mt
      have:=sm t;omega
    have:=WordRoll.squeeze tc b (fun k _=>by have:=sm k;have:=cc k;omega) t mt
    have:=sm t;omega
  intro c
  rw [eL,eR,eS,eO]
  cases e:dec c <;> simp [fill,e]

theorem sharp (p:Packet sc u z old a x.val sender g) {rd:Ready sc u old}
    (tr:Debit rd G a E bill) (mem:x.val∈Raw.birth old a)
    (engaged:old.line.desk.s.g.role x.val≠.idle):
    Tiny sc u 4 (WordSize.now a) ∨ Tiny sc u 4 (Raw.offset old sender+WordSize.now a):=by
  have off:old.line.desk.s.g.role x.val≠.plus:=fun e=>
    (_root_.of_decide_eq_true (List.mem_filter.mp mem).2:x.val∉Raw.plus old) ((Raw.membership rd).mpr e)
  rcases Raw.Birth.clock tr x.property off engaged with small|⟨_,r,mk,plus,cost⟩
  · exact .inl small
  have selected:=p.use
  unfold Raw.Birth.sponsor at selected
  split at selected
  · rw [Option.some.inj (selected.1.symm.trans mk)]
    exact .inr cost
  exact False.elim (selected.1 ⟨r,mk,plus⟩)

#print axioms sharp
#print axioms aligned
end Rise
end Account
end Bias
end WordRAM.Native
