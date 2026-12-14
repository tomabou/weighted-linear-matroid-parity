import PortArmCompare
import ForestDiary
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Decoding finite root stacks, with no predecessor oracle. The two
stacks yield all raw labels on both tracks in order. Consequently they
determine both the literal fork in the equal-root case and the ordered
diary word in the distinct-root case. -/
namespace PortArm
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Replay (Untouched jumped hop hopRun)
open StencilPort (header)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanArena (mark dynamic Stays Arena)
set_option maxHeartbeats 920000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P} {tab : Table}
  {N A B T L D t b i j p q k R : Nat} {f : Nat→Nat} {g : Nat→Bool}

open ForestLine.Executable (Book Desk Cutout trim)
namespace Stack
variable {s : Book P} {z₀ z₁ xs ys : List Nat} {E H V J a c d e h r : Nat}

open ForestLine.Executable (Diary)
variable {v : Desk F P} {w : Cutout}

def label (x : Ctrl F P) (address : Nat) := x.index (address+1)-1

def readNames (x : Ctrl F P) : Nat→Nat→List Nat
  | _, 0 => []
  | p, n+1 => label x (x.index p) :: readNames x (p+1) n

def readPair (x : Ctrl F P) : Cutout :=
  ⟨label x (x.index 16),label x (x.index 17),
    readNames x (x.index 12) (x.index 13-x.index 12),
    readNames x (x.index 14) (x.index 15-x.index 14)⟩

def word (d : Diary) (x : Ctrl F P) :=
  let w := readPair x
  (d.J w.i ++ w.xs.flatMap (fun y=>d.I y++d.J y)) ++
    (d.J w.j ++ w.ys.flatMap (fun y=>d.I y++d.J y))

def readFork (f : Nat→Nat) (x : Ctrl F P) :=
  let w := readPair x
  trim f w.i w.j w.xs w.ys

theorem readID (dir : Slots T N x f) (hi : i<N) : label x (slot T i)=i := by
  rw [label,dir.name _ hi,Nat.add_sub_cancel]

theorem Pile.read (p : Pile T x B E xs) (dir : Slots T N x f) (hi : ∀ i∈xs,i<N) :
    readNames x B (E-B)=xs := by
  induction xs generalizing B with
  | nil => rw [←p.len,List.length_nil,Nat.add_zero,Nat.sub_self,readNames]
  | cons i xs ih =>
    obtain ⟨head,lt,tail⟩ := p.pop
    rw [show E-B=E-(B+1)+1 by omega,readNames,head,readID dir (hi _ List.mem_cons_self)]
    exact congrArg (List.cons i) (ih tail (fun _ h=>hi _ (List.mem_cons_of_mem _ h)))

theorem Cursor.decoded (c : Cursor T N x w) (dir : Slots T N x f) : readPair x=w := by
  rw [readPair,c.i,c.j,readID dir c.fitI,readID dir c.fitJ,c.left.pile.read dir c.left.fit,
    c.right.pile.read dir c.right.fit]

theorem Cursor.fork (c : Cursor T N x (rootPair v i j)) (dir : Slots T N x v.s.g.block) :
    readFork v.s.g.block x=v.indexedFork i j := by
  rw [readFork,c.decoded dir]
  rfl

theorem Cursor.word (c : Cursor T N x (rootPair v i j)) (dir : Slots T N x f) (d : Diary) :
    Stack.word d x=d.walk v i j := by
  rw [Stack.word,c.decoded dir]
  rfl

#print axioms Cursor.decoded
#print axioms Cursor.fork
#print axioms Cursor.word
end Stack
end PortArm
