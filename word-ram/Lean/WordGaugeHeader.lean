import WordGaugeHigh
import WordFieldArena
import WordThreadRoute
/-! Shared ordinary address map. Slots below D+11N are not touched. Each
physical name has three words, including the N+1 inactive marker. A logical
directory and the current axis order each use one additional word per label. -/
namespace WordRAM.Native.Pane
open Ordinary Probe ParityCode Lean.Grind ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordRelative.Source WordOrbit.Packed WordOrbit.Address
open RollCode (Tape)
open PortBill (physical)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7200
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y : Sheet F P} {T : TensorBlocks.Table}
  {b D N n t i j z k p : Nat} {s : Frontline F P} {name : Nat→Nat} {X Y : Tape F}
  {S : FiveStore.Store F}

def address (D N z : Nat) := D+11*N+3*z
def key (D N i : Nat) := D+14*N+i
def order (D N j : Nat) := D+15*N+j
def live (s : Frontline F P) (name : Nat→Nat) (z : Nat) :=
  ∃i∈s.desk.shelf.axes,name i=z

structure Directory (b n D N : Nat) (X : Tape F) (s : Frontline F P) (name : Nat→Nat) : Prop where
  lo : 42≤D+11*N
  hi : D+16*N≤n
  cap : Small b n
  hdr : ∀i∈s.desk.shelf.axes, Consult.Header b n X s name i (address D N (name i))
  absent : ∀z<N, ¬ live s name z → X.ix (address D N z+2)=N+1
  ptr : ∀i∈s.desk.shelf.axes, X.ix (key D N i)=address D N (name i)
  list : ∀j i,s.desk.shelf.axes[j]?=some i → X.ix (order D N j)=address D N (name i)

structure Row where
  logical : Nat
  slot : Nat
  block : Nat
  side : Nat

def records (s : Frontline F P) (name : Nat→Nat) (i : Nat) : Row :=
  ⟨i,name i,s.desk.s.g.block i,if i∈s.desk.shelf.rows then 0 else 1⟩

def touch (D N j : Nat) (r : Row) (f : Nat→Nat) (q : Nat) :=
  let h:=address D N r.slot
  if q=h then r.block else if q=h+1 then r.side else if q=h+2 then r.slot
  else if q=key D N r.logical then h else if q=order D N j then h else f q

def write (D N : Nat) (f : Nat→Nat) : Nat → List Row → Nat→Nat
  | _,[]=>f
  | j,r::rs=>touch D N j r (write D N f (j+1) rs)

def wipe (D N : Nat) (f : Nat→Nat) : Nat → Nat → Nat
  | 0,q=>f q
  | k+1,q=>if q=address D N k+2 then N+1 else wipe D N f k q

theorem wiped (f : Nat→Nat) (lt : z<k) : wipe D N f k (address D N z+2)=N+1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [wipe];split
    · rfl
    next ne => exact ih (by unfold address at ne;omega)

abbrev fits (name : Nat→Nat) (N : Nat) (xs : List Nat) := ∀i∈xs,i<N ∧ name i<N
abbrev line (s : Frontline F P) (name : Nat→Nat) (f : Nat→Nat) (D N j : Nat) (xs : List Nat) :=
  write D N f j (xs.map (records s name))
variable {xs : List Nat} {f : Nat→Nat}

theorem keep (fit : fits name N xs) (len : j+xs.length≤N)
    (skip : z<D+11*N ∨ D+16*N≤z) : line s name f D N j xs z=f z := by
  induction xs generalizing j with
  | nil => rfl
  | cons i xs ih =>
    have a:=fit i (List.mem_cons_self ..)
    rw [List.length_cons] at len
    have e := ih (fun _ m=>fit _ (List.mem_cons_of_mem _ m)) (j:=j+1) (by omega)
    simp only [line,List.map_cons,write,touch,records,address,key,order] at *
    grind

theorem miss (fit : fits name N xs) (len : j+xs.length≤N) (lt : z<N)
    (off : ∀i∈xs,name i≠z) :
    line s name f D N j xs (address D N z+2)=f (address D N z+2) := by
  induction xs generalizing j with
  | nil => rfl
  | cons i xs ih =>
    have a:=fit i (List.mem_cons_self ..)
    have b:=off i (List.mem_cons_self ..)
    rw [List.length_cons] at len
    have e := ih (fun _ m=>fit _ (List.mem_cons_of_mem _ m)) (j:=j+1) (by omega)
      (fun _ m=>off _ (List.mem_cons_of_mem _ m))
    simp only [line,List.map_cons,write,touch,records,address,key,order] at *
    grind

theorem tab (fit : fits name N xs) (len : j+xs.length≤N) (entry : xs[k]?=some i) :
    line s name f D N j xs (order D N (j+k))=address D N (name i) := by
  induction xs generalizing j k with
  | nil => contradiction
  | cons r xs ih =>
    have a:=fit r (List.mem_cons_self ..)
    rw [List.length_cons] at len
    have ft := fun l (m : l∈xs)=>fit l (List.mem_cons_of_mem _ m)
    cases k with
    | zero =>
      cases Option.some.inj entry
      simp only [line,List.map_cons,write,touch,records,address,key,order]
      grind
    | succ k =>
      have e := ih ft (j:=j+1) (by omega) (k:=k) entry
      simp only [line,List.map_cons,write,touch,records,address,key,order] at *
      rw [show j+(k+1)=j+1+k by omega]
      grind

#print axioms keep
#print axioms miss
#print axioms tab
end WordRAM.Native.Pane
