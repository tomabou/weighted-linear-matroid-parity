import WordClockTournament
import WordClockFilter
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



def admitted (a : Sheet F P) (r s : Bool) (i : Nat) :=
  decide ((task a).g.pos i=s ∧ (role a i=.plus ∨ role a i=.idle)) &&
    (FiveScan.high (task a) i == r)

def raw (a : Sheet F P) (r s : Bool) := (task a).xs.filter (admitted a r s)

theorem stableAxis (ready : ReadyClock sc u a) (r s : Bool) :
    FiveScanFast.axis (task a) r s = (raw a r s).mergeSort (FiveScan.heightLe (task a)) := by
  rw [FiveScanFast.axis,FiveScan.group,FiveScan.sortedAxis,List.filter_filter]
  refine WordClockTrace.filterSort (task a).xs ready.1.state.mounted.st.armed.ready.live.sparse.1
    _ ?_ ?_ (admitted a r s)
  · simp only [FiveScan.heightLe,decide_eq_true_eq];intros;grind
  · simp only [FiveScan.heightLe,Bool.or_eq_true,decide_eq_true_eq];intros;grind

def bankKey (a : Sheet F P) (r : Bool) (i : Nat) :=
  if r then hgt a i - WordClockMin.o a else hgt a i

theorem bankOrder (a : Sheet F P) (r : Bool) (i j : Nat) :
    FiveScan.heightLe (task a) i j = decide (bankKey a r i ≤ bankKey a r j) := by
  change decide (hgt a i≤hgt a j)=_
  apply decide_eq_decide.mpr
  unfold bankKey;split <;> grind only

variable {lane side : Bool}

theorem laneInfo (m : i∈raw a lane side) :
    i∈a.line.desk.shelf.axes ∧ (role a i=.plus ∨ role a i=.idle) ∧
    decide (role a i=.plus)=lane := by
  obtain ⟨p,c⟩ := List.mem_filter.mp m
  simp only [admitted,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at c
  exact ⟨p,c.1.2,c.2⟩

theorem quoteAxis (ready : ReadyClock sc u a) (m : i∈raw a lane side) :
    Quote sc u a (bankKey a lane i) (bankKey a lane i) 0 := by
  obtain ⟨ax,s,tag⟩ := laneInfo m
  obtain ⟨f,t,b⟩ := Tiny.zero sc u (by decide : (0:Int)≤0)
  refine ⟨by grind only,?_⟩
  rcases s with p|p
  · have g : lane=true := tag.symm.trans (decide_eq_true p)
    have l := thinOff (ok:=ready.1) ⟨_,p⟩
    rw [ready.1.state.folios.correspon.labels] at l
    rw [bankKey,ite_eq_left g]
    refine ⟨_,_,l,⟨t,fun j => by have := b j; omega⟩,?_⟩
    intro j
    have r := common (snap ready.1) ⟨_,p⟩ j
    have zero := b j
    unfold near at r
    unfold Stitch.sender dig
    omega
  · have g : lane=false := tag.symm.trans (by simp [p])
    obtain ⟨α,z,sm⟩ := idleSmall (snap ready.1) ready.2 ax p
    rw [bankKey,g,ite_eq_right (by decide : false ≠ true)]
    refine ⟨_,_,⟨z,sm⟩,⟨t,fun j => by have := b j; omega⟩,?_⟩
    intro j;have v := sm j;have u0:=b j;have := center a.line.desk.shelf.B j;omega

theorem quoteCut (ready : ReadyClock sc u a) (sender : role a i=.plus)
    (m : j∈raw a lane side) :
    Quote sc u a (pair sc a (i,j)) (legs sc a (i,j)).1 (legs sc a (i,j)).2 ∧
    FiveScanFast.lower (task a) i j = decide (¬ pair sc a (i,j) ≤ -WordClockMin.o a) ∧
    FiveScanFast.upper (task a) i lane j = WordClockMin.cutoff a (pair sc a (i,j)) := by
  obtain ⟨ax,s,tag⟩ := laneInfo m
  have h : both a (i,j)=lane := by simp [both,sender,tag]
  refine ⟨quotePair ready.1 ready.2 sender ax s,?_,?_⟩
  · rw [WordClockMin.lower sc a (i,j)]
    apply decide_eq_decide.mpr;grind only
  rw [←h];exact WordClockMin.upper _ _ _

#print axioms stableAxis
#print axioms quoteAxis
#print axioms quoteCut
end Alarm
end WordRAM.Native
