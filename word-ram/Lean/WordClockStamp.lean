import WordClockDispatch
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

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {T : TensorBlocks.Table} {a : Sheet F P}
  {b f m r w W : Nat} {H : File b} {σ : State b f}
  {C : Codec F f} {I : InputROM b f} {code : List Code}
  {V : Store} {M : Nat → Int} {dec : Coord→Option Nat}
  {h : Enabled T sc u a} {x : a.line.desk.s.Sender}
  {o y : Nat→Int} {i j k : Nat}



namespace Alarm
open WordClockMin (pair score bid face role hgt both falling)
open WordSize (mainAxis maxPrice)
open WordSize
variable {α β γ η : Nat→Int} {X Y Z : Lex P} {A B D G : Int} {g : Nat × Nat}

structure Stamp (sc : Scalars P) {u : Input F P} (a : Sheet F P) (X : Lex P) (A B : Int)
    (α β : Nat→Int) : Prop where
  amount : Piece sc (List.range (grand u)) X (A+B) (fun l => α l+β l)
  centered : ∀ l, -14 ≤ α l+β l-mid a.line.desk.shelf.B l ∧
      α l+β l-mid a.line.desk.shelf.B l ≤ 14

def SmallStamp (sc : Scalars P) (u : Input F P) (a : Sheet F P) (W : Nat) (X : Lex P)
    (α β : Nat→Int) :=
  ∃ A B, Stamp (u:=u) sc a X A B α β ∧ A.natAbs≤2*maxPrice u W ∧
    B.natAbs≤2*maxPrice u W ∧ ∀ l, (α l).natAbs≤16 ∧ (β l).natAbs≤16

noncomputable def halfTag (h : Enabled T sc u a) (x : a.line.desk.s.Sender) :=
  h.catalogue.tree.digit x

abbrev bias (a : Sheet F P) (x : a.line.desk.s.Sender) :=
  hgt a x.val-WordClockMin.o a

theorem split (h : Enabled T sc u a) (input : Axis.Integers sc u W)
    (x : a.line.desk.s.Sender) :
    ∃ z : Int, z.natAbs ≤ maxPrice u W ∧
      Piece sc (List.range (grand u)) (half sc (bias a x)) z (halfTag h x) ∧
      (∀ l, near a.line.desk.shelf.B l (halfTag h x l)) ∧
      (∀ l, (halfTag h x l).natAbs ≤ 2) := by
  obtain ⟨z,m,b⟩ := (guarded h.big h.even h.legal input h.reached).sender x.val x.property
  have rel : (mainAxis sc).R (half sc (bias a x)) z := by
    apply (mainAxis sc).half
    rw [halves];exact m
  have c := common h.reached.authorized.1.state.toRoundInvariant x
  refine ⟨z,b,⟨?_,rel⟩,c,?_⟩
  · rw [Tagged,halves,←h.reached.authorized.1.state.folios.correspon.labels]
    exact h.catalogue.tree.encode h.catalogue.equation x
  intro l
  have z : near _ _ (halfTag h x l) := c l
  have := center a.line.desk.shelf.B l
  unfold near at z;omega

theorem pp (h : Enabled T sc u a) (input : Axis.Integers sc u W)
    (x y : a.line.desk.s.Sender) :
    SmallStamp sc u a W (pair sc a (x.val,y.val)) (halfTag h x) (halfTag h y) := by
  obtain ⟨i,ib,p,ip,me⟩ := split h input x
  obtain ⟨j,jb,q,jp,mo⟩ := split h input y
  have id : pair sc a (x.val,y.val)=half sc (bias a x)+half sc (bias a y) := by
    have g : both a (x.val,y.val)=true :=
      decide_eq_true ⟨x.property,y.property⟩
    rw [WordClockMin.pair,score,ite_eq_left g]
    change half sc (bias a x+bias a y)=_
    have := halves sc (bias a x)
    have := halves sc (bias a y)
    have := halves sc (bias a x+bias a y)
    grind only
  rw [id]
  refine ⟨i,j,⟨p.add q,fun l => ?_⟩,by omega,by omega,fun l => ?_⟩
  · have l1 := ip l;have l2 := jp l;unfold near at l1 l2;omega
  · have := me l;have := mo l;omega

theorem mixed (h : Enabled T sc u a) (input : Axis.Integers sc u W)
    (x : a.line.desk.s.Sender) (tag : Tagged sc (List.range (grand u)) Y β)
    (small : ∀ l, -12≤β l ∧ β l≤12)
    (main : (mainAxis sc).Small (2*maxPrice u W) Y) :
    SmallStamp sc u a W (bias a x+Y) (activeDigit h x) β := by
  obtain ⟨i,ib,p,ip,me⟩ := split h input x
  obtain ⟨j,q,jb⟩ := main
  have both := p.add p
  rw [halves] at both
  refine ⟨i+i,j,⟨both.add (Piece.mk tag q),fun l => ?_⟩,by omega,jb,fun l => ?_⟩
  · have l1 := ip l;have := small l
    unfold near halfTag at l1;unfold activeDigit;omega
  · have l1 := me l;have := small l
    unfold halfTag at l1;unfold activeDigit;omega


theorem idle (h : Enabled T sc u a) (input : Axis.Integers sc u W)
    (x : a.line.desk.s.Sender) (m : j∈a.line.desk.shelf.axes) (roleJ : role a j=.idle) :
    ∃ β, SmallStamp sc u a W (pair sc a (x.val,j)) (activeDigit h x) β := by
  obtain ⟨β,q,b⟩ := exposed h.big h.even h.legal h.reached m roleJ
  have g : both a (x.val,j)=false := by simp [both,roleJ]
  rw [WordClockMin.pair,score,g,ite_eq_right (by decide : false ≠ true)]
  exact ⟨β,mixed h input x q b
    (((guarded h.big h.even h.legal input h.reached).values.history j m).mono (by omega))⟩

theorem cap (h : Enabled T sc u a) (input : Axis.Integers sc u W)
    (m : k∈a.book.cs) (f : falling a k=true) :
    ∃ (x : a.line.desk.s.Sender) (β : Nat → Int), x.val=Reopen.bud a.book k ∧
      SmallStamp sc u a W (bid a k) (activeDigit h x) β := by
  obtain ⟨p,q⟩ := WordClockMin.paid h.reached.authorized.1 m f
  obtain ⟨z,pos⟩ := h.reached.authorized.1.state.folios.indexed k m
  obtain ⟨β,e,b⟩ := tipTag pos.fact
  let x : a.line.desk.s.Sender := ⟨Reopen.bud a.book k,p⟩
  refine ⟨x,β,rfl,?_⟩
  rw [←q]
  apply mixed h input x e (fun l => by have := b l;omega)
  have c := (guarded h.big h.even h.legal input h.reached).values
  have v := c.history _ (h.reached.authorized.1.state.mounted.st.armed.ready.live.live p)
  rw [show a.book.p (Reopen.tip a.book k)=a.book.q k-hgt a (Reopen.bud a.book k) by
    unfold face bid at q;grind only]
  exact ((c.face k m).sub v).mono (by omega)

theorem current (h : Enabled T sc u a) (input : Axis.Integers sc u W)
    (left : role a g.1=.plus) (m : g.2∈a.line.desk.shelf.axes)
    (right : role a g.2=.plus ∨ role a g.2=.idle) :
    ∃ α β, SmallStamp sc u a W (pair sc a g) α β := by
  rcases right with pos|rest
  · exact ⟨_,_,pp h input ⟨_,left⟩ ⟨_,pos⟩⟩
  · exact ⟨_,idle h input ⟨_,left⟩ m rest⟩

theorem home (h : Enabled T sc u a) (input : Axis.Integers sc u W) :
    ∃ α, SmallStamp sc u a W (-WordClockMin.o a) α (fun _ => 0) := by
  obtain ⟨v,e,b⟩ := focus h.big h.even h.legal h.reached
  obtain ⟨z,r,t⟩ := (guarded h.big h.even h.legal input h.reached).origin.neg
  have t' := negative e
  rw [show -(WordClockMin.o a+WordClockMin.o a)= -WordClockMin.o a+ -WordClockMin.o a by grind only] at t'
  refine ⟨fun i => -v i,z,0,⟨?_,fun l => ?_⟩,by omega,by omega,fun l => ?_⟩
  · simp only [Int.add_zero]; exact ⟨t',r⟩
  · have := b l;omega
  · dsimp only;have := b l;have := center a.line.desk.shelf.B l;omega

#print axioms current
#print axioms cap
#print axioms home
#print axioms split
#print axioms pp
#print axioms mixed
end Alarm
end WordRAM.Native
