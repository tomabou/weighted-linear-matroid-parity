import WordLowSeedRank
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}

namespace Seed
open PortController (span totalColumns)
open SinglePortStart PortEvent PortPivot
open PortChart (Job)
open ParityPriceDigits (count)
variable {J : Job F P} {T : TensorBlocks.Table} {y : Ctrl F P}


variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
open Write

open PortController (slot loc Written)
open WordBootAuxCPU (atPC)
open WordBootGate (sample save)
open WordBootRow (Position)
variable {loop done p q z : Nat}

namespace Gate
abbrev lim (u : Input F P) := ParityPriceDigits.count u

structure Start (J : Job F P) (ρ : Env b) : Prop extends Header ρ (grand J.u) (span J.u) where
  line : atReg ρ .seen J.d.line
  top : atReg ρ .hit J.d.top
  mate : atReg ρ .blk J.d.mate
  cols : atReg ρ .width (lim J.u)
  rank : atReg ρ .blocks J.u.m

theorem Start.capture (s : Start J file.env) (i j : Nat) :
    Start J (save (save file .outer i) .dig j).env := by
  refine ⟨⟨⟨?_,?_,s.space⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals
    change atReg (bind (bind _ _ _) _ _) _ _
    apply one_saved _ (by decide);apply one_saved _ (by decide)
    first|exact s.one|exact s.neg|exact s.count|exact s.width|exact s.line|exact s.top|exact s.mate|exact s.cols|exact s.rank

def lastAt (J : Job F P) (j i : Nat) := PortPivot.last (Live J.u j) i
def toward (J : Job F P) (j i : Nat) : Int :=
  if accept J i j then if PortPivot.X J.u j i=0 then -1 else 1 else 0

def stored (J : Job F P) (h : Mem b) (j i : Nat) : Prop :=
  get h .gram 7 j 0=(lastAt J j i).getD 0 ∧
  get h .gram 7 j 1=((lastAt J j i).map (toward J j)).getD 0
def current (J : Job F P) (h : Mem b) (i j : Nat) : Prop :=
  ∀ d<lim J.u, stored J h d (if d<j then i+1 else i)

theorem current.next (p : current J h i (lim J.u)) : current J h (i+1) 0 := by
  intro d hd
  simpa only [hd,ite_true,Nat.not_lt_zero,ite_false] using p d hd

def update (h : Mem b) (i j : Nat) (v : Int) : Mem b :=
  put (put h .gram 7 j 0 i) .gram 7 j 1 v

def write (v : Expr) : Cmd :=
  .both (.store .gram (lit 7) (.reg .dig) .zero (.reg .outer))
    (.store .gram (lit 7) (.reg .dig) (.reg .labels) v)

theorem update_main : update h i j v .digit=h .digit := by
  funext a b c;simp [update,put]

theorem current.skip (p : current J h i j) (not : ¬Live J.u j i) :
    current J h i (j+1) := by
  intro d hd
  have a := p d hd
  by_cases e : d=j
  · subst d
    simp only [stored,lastAt,Nat.lt_succ_self,ite_true,PortPivot.last.eq_2,not,ite_false]
    simpa only [stored,lastAt,Nat.lt_irrefl,ite_false] using a
  simpa only [show d<j+1 ↔ d<j by omega] using a

theorem current.advance (p : current J h i j) (a : Start J ρ)
    (on : Live J.u j i) (bound : i<J.u.m) (hj : j<lim J.u) :
    current J (update h i j (toward J j i)) i (j+1) := by
  intro d hd
  have s7 := a.space.down (show 7≤66 by decide)
  have s1 := a.space.down (show 1≤66 by decide)
  have si := nat_fits (a.rank.small.down (Nat.le_of_lt bound))
  have sj := a.cols.small.down (Nat.le_of_lt hj)
  have fit : Fits _ (toward J j i) := a.toConst.fits (by unfold toward;repeat' first|split|omega)
  unfold stored update
  by_cases e : d=j
  · subst d
    simp only [lastAt,Nat.lt_succ_self,ite_true,PortPivot.last.eq_2,on,Option.map_some,Option.getD_some]
    rw [read_put _ _ _ s7 sj small_zero _ _ _ fit,ite_eq_right (by omega)]
    exact ⟨written s7 sj small_zero si,written s7 sj s1 fit⟩
  have sd := a.cols.small.down (Nat.le_of_lt hd)
  simp only [read_put _ _ _ s7 sd small_zero _ _ _ fit,
      read_put _ _ _ s7 sd small_zero _ _ _ si,
      read_put _ _ _ s7 sd s1 _ _ _ fit,
      read_put _ _ _ s7 sd s1 _ _ _ si,e,false_and,and_false,ite_false,
      show d<j+1 ↔ d<j by omega]
  exact p d hd

def cleanCell : Cmd := .both (.store .gram (lit 7) (.reg .dig) .zero .zero)
  (.store .gram (lit 7) (.reg .dig) (.reg .labels) .zero)
def clean : Cmd := .loop .dig (.reg .width) cleanCell

theorem empty (s : Start J ρ) (old : Mem b) (i : Nat) (si : i≤lim J.u) :
    ∃ h q, Steps old ρ .dig cleanCell i h q ∧ q≤1+41*i ∧ h .digit=old .digit ∧
      ∀ d<i,stored J h d 0 := by
  induction i with
  | zero => exact ⟨_,_,.start,by omega,rfl,by simp⟩
  | succ i ih =>
    obtain ⟨h,q,run,le,dig,data⟩ := ih (by omega)
    have mi := s.cols.small.down (show i≤lim J.u by omega)
    have a : Const (bind ρ .dig i) :=
      ⟨one_saved s.one (by decide),one_saved s.neg (by decide),s.space⟩
    have r : atReg (bind ρ .dig i) .dig i := one_bound mi
    have ex : Exec h (bind ρ .dig i) cleanCell (update h 0 i 0) 38 :=
      .both (.store (a.literal 7 (by decide)) (var_read r) zero_read .zero)
        (.store (a.literal 7 (by decide)) (var_read r) (var_read a.one) .zero)
    refine ⟨_,_,.step run mi ex,by omega,update_main.trans dig,?_⟩
    intro d hd
    have s7 := s.space.down (show 7≤66 by decide)
    have s1 := s.space.down (show 1≤66 by decide)
    have sd := s.cols.small.down (show d≤lim J.u by omega)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with lt|rfl
    · unfold stored update
      simp only [Int.natCast_zero,read_put _ _ _ s7 sd small_zero _ _ _ fits_zero,
        read_put _ _ _ s7 sd s1 _ _ _ fits_zero,Nat.ne_of_lt lt,false_and,and_false,ite_false]
      exact data _ lt
    unfold stored update
    simp only [Int.natCast_zero,lastAt,PortPivot.last.eq_1,Option.map_none,Option.getD_none]
    rw [read_put _ _ _ s7 sd small_zero _ _ _ fits_zero,ite_eq_right (by omega)]
    exact ⟨written s7 sd small_zero fits_zero,written s7 sd s1 fits_zero⟩

theorem initScan (s : Start J ρ) (old : Mem b) :
    ∃ h q,Exec old ρ clean h q ∧ q≤4+41*lim J.u ∧ h .digit=old .digit ∧ current J h 0 0 := by
  obtain ⟨_,_,r,l,d,z⟩ := empty s old _ (Nat.le_refl _)
  exact ⟨_,_,.loop (var_read s.cols) r,by omega,d,fun i hi=>by simpa using z i hi⟩

#print axioms initScan
end Gate
end Seed
end WordRAM.Native.Low32
