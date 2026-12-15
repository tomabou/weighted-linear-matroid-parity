import WordGaugeEvent
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Relay
open WordOrbit.Parent Double
variable {d e : Nat} {A : Agenda} {oldBook newBook : Book P}

def Table (h : Mem b) := ∀k,Small b k→0≤get h .gram 8 4 k
def key (h : Mem b) (k : Nat) := (get h .gram 8 4 k).natAbs
def parent (h : Mem b) (k : Nat) := key h (k+1)
theorem Table.read (a : Table h) (sm : Small b k) : get h .gram 8 4 k=key h k:=by
  have :=a k sm;unfold key;omega

def putKey (h : Mem b) (k v : Nat) := put h .gram 8 4 k v

theorem Table.write (a : Table h) (s : Small b 8) (ve : Small b e) :
    Table (putKey h k e) ∧
      ∀j,Small b j→key (putKey h k e) j=if j=k then e else key h j:=by
  constructor
  · intro j sj
    unfold putKey
    rw [read_put _ _ _ s (s.down (by decide)) sj _ _ _ (nat_fits ve),a.read sj]
    split <;> omega
  intro j sj
  unfold key putKey
  rw [read_put _ _ _ s (s.down (by decide)) sj _ _ _ (nat_fits ve)]
  split <;> split <;> grind

theorem across (a : Const ρ) (tr : tracks old p n f) (fr : Frame old h 8 4)
    (l : p≤33) (ne : p≠4) : tracks h p n f :=
  fun i m=>(fr.gr 8 (a.space.down (by decide)) p (a.space.down (by omega)) (.inr ne) i).trans (tr i m)

def oldAt := Double.read 4 (readAt 0)
theorem oldValue (a : Const ρ) (m : tracks h 0 n f) (t : Table h) (l : i<n)
    (si : atReg ρ .inner i) :
    Eval h ρ oldAt (key h (f i)) 47 ∧ Small b (key h (f i)) := by
  obtain ⟨e,sm⟩:=trackRead a m l si (by decide)
  exact Double.load a (by decide) e (t.read sm)

def result (d e : Nat) (f : Nat→Nat) (n : Nat) (i : Nat) (a : Nat) :=
  if ((List.range n).map f).contains i then Book.reroute d e a else a

theorem advance : result d e f (n+1) i k =
    if i=f n then Book.reroute d e (result d e f n i k) else result d e f n i k := by
  simp [result,List.range_succ,Book.reroute]
  by_cases h:∃a,a<n ∧ f a=i <;> simp [h] <;> grind

def chosen := Expr.test (.add oldAt (.mul (.reg .scale) (.reg .ti)))
  (.add (.reg .tj) (.mul .zero (lit 21))) oldAt
def shift := Cmd.loop .inner (.reg .terms) (putAt 4 (readAt 0) chosen)

theorem newValue (a : Const ρ) (m : tracks h 0 n f) (t : Table h) (l : i<n)
    (si : atReg ρ .inner i) (from_ : atReg ρ .ti d) (to_ : atReg ρ .tj e) :
    Eval h ρ chosen (Book.reroute d e (key h (f i))) 99 ∧ Small b (Book.reroute d e (key h (f i))) := by
  obtain ⟨old,v⟩:=oldValue a m t l si
  have hd:=from_.small
  have zn : Fits b (-1*(d:Int)):=by unfold Small at hd;unfold Fits;omega
  have fit : Fits b ((key h (f i):Int)+ -1*(d:Int)):=by unfold Small at hd v;unfold Fits;omega
  have check:=Eval.add old (.mul (var_read a.neg) (var_read from_) zn) fit
  unfold Book.reroute
  split
  next eq=>
    rw [show (key h (f i):Int)+ -1*(d:Int)=0 by omega] at check
    have zz:=Eval.mul (h:=h) (ρ:=ρ) .zero (a.literal (21:Nat) (by decide))
      (show Fits b (0*(21:Nat)) by simp [fits_zero])
    rw [Int.zero_mul] at zz
    have zz':=Eval.add (var_read to_) zz (by rw [Int.add_zero];exact to_.fit)
    rw [Int.add_zero] at zz'
    exact ⟨.yes check zz',to_.small⟩
  next ne=>exact ⟨.no check (by omega) old,v⟩

#print axioms newValue
end Relay
end WordRAM.Native.Low32.Chrono
