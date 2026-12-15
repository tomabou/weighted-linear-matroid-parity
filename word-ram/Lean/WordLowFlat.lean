import WordLowProbe
import WordTreeContact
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

open WordTree (Tree names leaves chain)
open Reopen Reopen.Gauge
variable {w : Books P} {t₀ : Tree} {dir : Nat→Nat} {d : Nat} {ks : List Nat}

open WordOrbit.Raw (probe difference localDigit prior)
variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}

namespace Flat
variable {x : Sheet F P} {xs : List Nat} {T : TensorBlocks.Table}
open ParityShieldPort (depth)

def key (w : Books P) (j : Nat) := w.cs[j]?.getD 0
def atAxis (xs : List Nat) (j : Nat) := xs[j]?.getD 0

def top (r : Nat) (w : Books P) (i : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => if w.sets (key w t) i then r+2*t+1 else top r w i t

def paid (w : Books P) (t i : Nat) := depth w.sets w.q (w.cs.take t) i

theorem key_mem (mt : t<w.cs.length) : key w t∈w.cs := by
  rw [key,List.getElem?_eq_getElem mt];exact List.getElem_mem mt
theorem axis_mem (mt : t<xs.length) : atAxis xs t∈xs := by
  rw [atAxis,List.getElem?_eq_getElem mt];exact List.getElem_mem mt

theorem pay (mt : t<w.cs.length) (i : Nat) :
    paid w (t+1) i = if w.sets (key w t) i then paid w t i + w.q (key w t)
      else paid w t i := by
  unfold paid
  rw [←WordTree.depth_sum,←WordTree.depth_sum,List.take_succ_eq_append_getElem mt,
    key,List.getElem?_eq_getElem mt]
  simp only [WordTree.above,List.filter_append,List.map_append,WordTree.app,Option.getD_some]
  by_cases e : w.sets w.cs[t] i=true
  · simp [e]; grind only
  simp [Bool.eq_false_iff.mpr e];grind only

theorem agree (w : Books P) (t i j : Nat)
    (same : ∀k∈w.cs.take t,w.sets k i=w.sets k j) : paid w t i=paid w t j := by
  unfold paid
  generalize w.cs.take t=ks at *
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [depth,depth,same k List.mem_cons_self,ih (fun l ml=>same l (List.mem_cons_of_mem _ ml))]

theorem prior (a : Docket w) (lt : t<w.cs.length) (on : w.sets (key w t) i=true) :
    paid w t i=paid w t (tip w (key w t)) := by
  have ord := (WordTree.ordered a.shape).sublist (List.take_sublist (t+1) w.cs)
  rw [List.take_succ_eq_append_getElem lt] at ord
  have eq : w.cs[t]=key w t := by simp [key,List.getElem?_eq_getElem lt]
  rw [eq] at ord
  apply agree
  intro k mk
  exact (List.pairwise_append.mp ord).2.2 k mk _ List.mem_cons_self _ _ on
    (a.both (key_mem lt)).1

def steps (w : Books P) (xs : List Nat) := 2*w.cs.length + xs.length

structure Tape (h : Mem b) (w : Books P) (xs : List Nat) (dir : Nat→Nat) (r : Nat) : Prop where
  links : ∀j<w.cs.length,Op h (r+2*j) (dir (w.link (key w j)).1) (dir (w.link (key w j)).2) 1
  roll : ∀j<w.cs.length,Op h (r+2*j+1) (top r w (tip w (key w j)) j) (r+2*j) 1
  leaf : ∀j<xs.length,Op h (r+2*w.cs.length+j) (dir (atAxis xs j))
    (top r w (atAxis xs j) w.cs.length) (-1)

def PriceAt (sc : Scalars P) (w : Books P) (h : Mem b) (n r t : Nat) :=
  ∀ i,top r w i t<r+2*t ∧ Has sc h n (top r w i t) (paid w t i)

abbrev axes (x : Sheet F P) := x.line.desk.shelf.axes

theorem cuts (ok : Ready sc u x) (tape : Tape old x.book (axes x) dir r)
    (reg : Registers ρ n r (steps x.book (axes x)))
    (pre : InputAt sc n x old dir r 0)
    (t : Nat) (lt : t≤x.book.cs.length) :
    ∃ h,Fast old h ρ n r (2*t) ∧ PriceAt sc x.book h n r t := by
  induction t with
  | zero => exact ⟨old,Fast.start _ _ _ _,fun _=>pre.zero⟩
  | succ t ih =>
    obtain ⟨h,fast,val⟩ := ih (by omega)
    have st := ok.state.mounted.st
    have mk := key_mem lt
    obtain ⟨mi,mj⟩ := st.escrow.axes mk
    obtain ⟨hi,ai⟩ := pre.base _ mi
    obtain ⟨hj,aj⟩ := pre.base _ mj
    have room : 2*t+1<steps x.book (axes x) := by unfold steps;omega
    obtain ⟨h₁,step₁,fr₁,q⟩ := Fast.next reg fast (by omega) (tape.links _ lt) (by omega)
      (by omega) (ai.kept fast.toFrame hi) (aj.kept fast.toFrame hj)
    change Has sc h₁ n (r+2*t) (x.book.p _+x.book.p _) at q
    rw [st.escrow.due _ mk] at q
    obtain ⟨low,up⟩ := val (tip x.book (key x.book t))
    have op := tape.roll _ lt
    rw [Nat.add_assoc] at op
    obtain ⟨h₂,step₂,fr₂,c⟩ := Fast.next reg step₁ room op (by omega) (by omega) (up.kept fr₁ low) q
    rw [show 2*(t+1)=2*t+1+1 by omega]
    refine ⟨h₂,step₂,fun i=>?_⟩
    rw [pay lt,top]
    split
    next on =>
      rw [prior (Slice.docket st ok.state.mounted.stock.cab) lt on]
      exact ⟨by omega,c⟩
    obtain ⟨a,z⟩ := val i
    exact ⟨by omega,(z.kept fr₁ a).kept fr₂ (by omega)⟩

def addr (w : Books P) (r j : Nat) := r+2*w.cs.length+j

theorem leaves (tape : Tape old x.book (axes x) dir r)
    (reg : Registers ρ n r (steps x.book (axes x)))
    (pre : InputAt sc n x old dir r 0)
    (fast : Fast old h ρ n r (2*x.book.cs.length))
    (val : PriceAt sc x.book h n r x.book.cs.length)
    (t : Nat) (lt : t≤(axes x).length) :
    ∃ y,Fast old y ρ n r (2*x.book.cs.length+t) ∧ Frame h y n (r+2*x.book.cs.length) ∧
      ∀ j<t,Has sc y n (addr x.book r j) (H x.book (atAxis (axes x) j)) := by
  induction t with
  | zero => exact ⟨h,fast,Frame.refl,fun _ m=>False.elim (Nat.not_lt_zero _ m)⟩
  | succ t ih =>
    obtain ⟨y,step,frame,all⟩ := ih (by omega)
    obtain ⟨hi,pi⟩ := pre.base _ (axis_mem lt)
    change dir (atAxis (axes x) t)<r at hi
    obtain ⟨hj,q⟩ := val (atAxis (axes x) t)
    have op := tape.leaf _ lt
    rw [Nat.add_assoc] at op
    obtain ⟨z,next,fr,c⟩ := Fast.next reg step (by unfold steps;omega) op (by omega) (by omega)
      (pi.kept step.toFrame hi) (q.kept frame hj)
    refine ⟨z,next,frame.compose (fr.shorter (by omega)),?_⟩
    intro j l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with earlier|rfl
    · exact (all j earlier).kept fr (by unfold addr;omega)
    unfold paid at c
    rw [List.take_length] at c
    rw [addr,Nat.add_assoc]
    exact c

/-- Compact metadata, independent of numerical prices. -/
structure Index (h : Mem b) (w : Books P) (xs : List Nat) (dir : Nat→Nat) (r : Nat) : Prop where
  dim : ∀ i ∈ xs,dir i<r
  lhs : ∀j<w.cs.length,get h .gram 2 j 0=dir (w.link (key w j)).1
  rhs : ∀j<w.cs.length,get h .gram 2 j 1=dir (w.link (key w j)).2
  tipAt : ∀j<w.cs.length,get h .gram 2 j 2=dir (tip w (key w j))
  ptr : ∀j<xs.length,get h .gram 3 j 0=dir (atAxis xs j)
  mask : ∀j<w.cs.length,∀i∈xs,get h .gram 4 j (dir i)=if w.sets (key w j) i then 1 else 0

#print axioms cuts
#print axioms leaves
end Flat
end WordRAM.Native.Low32
