import WordClockBranch
import WordCPUOrigin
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
  {ok : Rotor.Ready sc u a} {D E : PortLedger.Record} {bill : Bill}
  {post : Sheet F P} {K : Nat}

abbrev Ground (u : Input F P) := List.range (grand u)

/-- The same raw rows can serve as a comparison key, the eventual chosen
amount and a persistent reference for the next event. -/
def Quote (sc : Scalars P) (u : Input F P) (a : Sheet F P) (X L R : Lex P) :=
  L+R=X ∧ ∃ α β, Thin sc (Ground u) L α ∧ Thin sc (Ground u) R β ∧
    ∀ i, -14≤α i+β i-mid a.line.desk.shelf.B i ∧ α i+β i-mid a.line.desk.shelf.B i≤14

def legs (sc : Scalars P) (a : Sheet F P) (g : Nat × Nat) : Lex P × Lex P :=
  if both a g then
    (half sc (hgt a g.1-WordClockMin.o a),half sc (hgt a g.2-WordClockMin.o a))
  else (hgt a g.1-WordClockMin.o a,hgt a g.2)

def capLegs (a : Sheet F P) (k : Nat) : Lex P × Lex P :=
  (hgt a (bud a.book k)-WordClockMin.o a,a.book.p (tip a.book k))

theorem quoteSingle (a0 : Rotor.Ready sc u a) (x : a.line.desk.s.Sender)
    (rest : Tiny sc u 12 Y) :
    Quote sc u a (bias a x + Y) (bias a x) Y := by
  obtain ⟨β,p,q⟩ := rest
  have r := thinOff (ok:=a0) x
  rw [a0.state.folios.correspon.labels] at r
  refine ⟨rfl,_,β,r,⟨p,q⟩,fun i => ?_⟩
  have := common (snap a0) x i
  have := q i
  unfold near at *
  unfold Stitch.sender dig
  omega

theorem quotePair (a0 : Rotor.Ready sc u a) (rest : Rest sc u a.line a.book)
    (p : role a g.1=.plus) (n : g.2∈a.line.desk.shelf.axes)
    (q : role a g.2=.plus ∨ role a g.2=.idle) :
    Quote sc u a (pair sc a g) (legs sc a g).1 (legs sc a g).2 := by
  let x : a.line.desk.s.Sender := ⟨_,p⟩
  rcases q with pp|idle
  · let y : a.line.desk.s.Sender := ⟨_,pp⟩
    have r (z : a.line.desk.s.Sender) : Thin sc (Ground u) (half sc (bias a z)) (dig (snap a0) z) := by
      constructor
      · unfold Ground
        rw [Tagged,halves,←a0.state.folios.correspon.labels]
        exact (cat (snap a0)).tree.encode (cat (snap a0)).equation z
      intro i;have := (cat (snap a0)).tree.bounded z i;unfold dig;omega
    have yes : both a g=true := decide_eq_true ⟨p,pp⟩
    simp only [legs,WordClockMin.pair,score,yes,ite_true]
    refine ⟨?_,_,_,r x,r y,fun i => ?_⟩
    · have := halves sc (hgt a g.1-WordClockMin.o a)
      have := halves sc (hgt a g.2-WordClockMin.o a)
      have := halves sc (hgt a g.1-WordClockMin.o a+(hgt a g.2-WordClockMin.o a))
      grind only
    have := common (snap a0) x i;have := common (snap a0) y i
    unfold near at *;unfold dig;omega
  have no : both a g=false := by simp [both,idle]
  simp only [legs,WordClockMin.pair,score,no,Bool.false_eq_true,ite_false]
  exact quoteSingle a0 x (idleSmall (snap a0) rest n idle)

theorem quoteCap (a0 : Rotor.Ready sc u a) (m : k∈a.book.cs) (f : falling a k=true) :
    Quote sc u a (bid a k) (capLegs a k).1 (capLegs a k).2 := by
  obtain ⟨p,z⟩ := WordClockMin.paid a0 m f
  obtain ⟨_,v⟩ := a0.state.folios.indexed _ m
  rw [←z]
  exact quoteSingle a0 ⟨_,p⟩ (Tiny.mono (tipTag v.fact) (by decide : (4:Int)≤12))

def winLegs (sc : Scalars P) (a : Sheet F P) :=
  match (scan a).winner with
  | some g => legs sc a g
  | none => capLegs a ((first a).getD 0)

theorem quoteWin (a0 : Rotor.Ready sc u a) (rest : Rest sc u a.line a.book)
    (time : a.time sc=some Z) :
    Quote sc u a (Z-WordClockMin.o a) (winLegs sc a).1 (winLegs sc a).2 := by
  rw [(WordClockMin.dispatch a0).1,WordClockMin.chosen] at time
  rcases (WordClockMin.strict a).2 with ⟨_,w,_⟩|⟨g,_,_,_,w,_,l⟩
  · rw [w] at time
    cases c : first a with
    | none => simp [c] at time
    | some k =>
      simp only [c,Option.map_some,Option.some.injEq] at time
      simp only [winLegs,w,c,Option.getD_some]
      rw [WordClockMin.stable] at c
      obtain ⟨m,f,_⟩ := Books.won c
      have := (WordClockMin.paid a0 m f).2
      rw [show Z-WordClockMin.o a=bid a k by grind only]
      exact quoteCap a0 m f
  simp only [w,Option.map_some,Option.some.injEq] at time
  simp only [winLegs,w]
  rw [show Z-WordClockMin.o a=pair sc a g by grind only]
  exact quotePair a0 rest l.plus l.right l.other

#print axioms quotePair
#print axioms quoteCap
#print axioms quoteWin
end Alarm
end WordRAM.Native
