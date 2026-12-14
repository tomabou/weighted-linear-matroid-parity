import PeelInit
import PeelFindRow
import PeelFindCol
import PeelShift
import PeelUpdate
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! In-place representation of the active subproblem. Raw rows, raw
columns, and degree cells have disjoint base addresses p, q, d.
The queue starts at a and ends at the running position h. -/
namespace PeelBoard
open PeelCode PeelArray PeelCount

structure Space (e : Scope) (p q d a h : Nat) (S T : List Nat) : Prop where
  low : e.lo≤p
  rows : p+S.length≤q
  cols : q+T.length≤d
  deg : d+S.length≤a
  head : a≤h
  room : h+2*S.length≤e.hi
  same : T.length=S.length
  sr : bound e.N S
  sc : bound e.N T

structure Active (e : Scope) (p q d a h : Nat) (S T U : List Nat) (x : State) : Prop where
  r0 : x.r 2=p
  r1 : x.r 3=p+S.length
  c0 : x.r 4=q
  c1 : x.r 5=q+T.length
  first : x.r 6=a
  next : x.r 7=h
  d0 : x.r 8=d
  d1 : x.r 9=d+S.length
  one : x.r 14=1
  rows : Block x.a p S
  cols : Block x.a q T
  cells : Block x.a d (degrees e S U)

structure Cut (e : Scope) (S T : List Nat) (i j : Nat) where
  l : List Nat
  r : List Nat
  b : List Nat
  c : List Nat
  row : S=l++i::r
  col : T=b++j::c
  rowTail : S.erase i=l++r
  colTail : T.erase j=b++c
  first : ∀ k∈l, 1<degree e k T
  one : degree e i T=1
  before : ∀ k∈b, e.lit i k=false
  hit : e.lit i j=true

variable {e : Scope} {p q d a h i j : Nat} {S T U : List Nat} {x y : State}

structure Mark (p q d : Nat) (w : Cut e S T i j) (x : State) : Prop where
  row : x.r 15=p+w.l.length
  col : x.r 16=q+w.b.length
  deg : x.r 17=d+w.l.length

theorem Space.order (s : Space e p q d a h S T) :
    e.lo≤p ∧ p+S.length≤q ∧ q+T.length≤d ∧ d+S.length≤a ∧ a≤h ∧ h+2*S.length≤e.hi :=
  ⟨s.low,s.rows,s.cols,s.deg,s.head,s.room⟩

theorem Space.advance (s : Space e p q d a h S T) (hi : i∈S) (hj : j∈T) :
    Space e p q d a (h+2) (S.erase i) (T.erase j) := by
  have := s.order
  have := s.same
  have := List.length_erase_of_mem hi
  have := List.length_erase_of_mem hj
  have := List.length_pos_of_mem hi
  exact ⟨s.low,by omega,by omega,by omega,by omega,by omega,by omega,s.sr.erase _,s.sc.erase _⟩

theorem Active.same (b : Active e p q d a h S T U x) (data : y.a=x.a)
    (fixed : ∀ k, 2≤k → k≤9 ∨ k=14 → y.r k=x.r k) : Active e p q d a h S T U y :=
  ⟨(fixed _ (by decide) (by decide)).trans b.r0,(fixed _ (by decide) (by decide)).trans b.r1,
    (fixed _ (by decide) (by decide)).trans b.c0,(fixed _ (by decide) (by decide)).trans b.c1,
    (fixed _ (by decide) (by decide)).trans b.first,(fixed _ (by decide) (by decide)).trans b.next,
    (fixed _ (by decide) (by decide)).trans b.d0,(fixed _ (by decide) (by decide)).trans b.d1,
    (fixed _ (by decide) (by decide)).trans b.one,
    by rw [data];exact b.rows,by rw [data];exact b.cols,by rw [data];exact b.cells⟩

theorem Cut.rowLen (w : Cut e S T i j) : S.length=w.l.length+1+w.r.length := by
  have q := congrArg List.length w.row
  rw [List.length_append,List.length_cons] at q;omega

theorem Cut.colLen (w : Cut e S T i j) : T.length=w.b.length+1+w.c.length := by
  have q := congrArg List.length w.col
  rw [List.length_append,List.length_cons] at q;omega

theorem Cut.iMem (w : Cut e S T i j) : i∈S := by rw [w.row];simp
theorem Cut.jMem (w : Cut e S T i j) : j∈T := by rw [w.col];simp

def pick := PeelFindRow.find ;;ₘ PeelFindCol.find

theorem select (s : Space e p q d a h S T) (b : Active e p q d a h S T T x)
    (w : Cut e S T i j) :
    ∃ y, Run e pick x y (10*S.length+14) ∧ Active e p q d a h S T T y ∧
      Mark p q d w y ∧ y.r 0=i ∧ y.r 1=j ∧ y.a=x.a := by
  have := s.order
  have := s.same
  have := w.rowLen
  have := w.colLen
  obtain ⟨z,f,v⟩ := PeelFindRow.run (p:=p) (d:=d)
    (by unfold Fits;omega) (by unfold Fits;omega) (w.row ▸ b.rows : Block x.a p (w.l++i::w.r))
    (show Block x.a d (degrees e (w.l++i::w.r) T) by rw [←w.row];exact b.cells)
    w.first w.one b.r0 b.d0 b.one
  have k := b.same v.data (fun _ hl hk => v.fixed _ hl (by omega))
  obtain ⟨y,g,u⟩ := PeelFindCol.run (p:=q) (by unfold Fits;omega)
    (show bound e.N (w.b++j::w.c) by rw [←w.col];exact s.sc) (s.sr _ w.iMem)
    (show Block z.a q (w.b++j::w.c) by rw [←w.col];exact k.cols) w.before w.hit v.row k.c0 k.one
  exact ⟨y,(f.seq g).mono (by omega),
    k.same u.data (fun _ _ _ => u.fixed _ (by omega) (by omega) (by omega)),
    ⟨(u.fixed _ (by decide) (by decide) (by decide)).trans v.atR,u.atC,
      (u.fixed _ (by decide) (by decide) (by decide)).trans v.atD⟩,
    (u.fixed _ (by decide) (by decide) (by decide)).trans v.row,u.col,u.data.trans v.data⟩

#print axioms Space.advance
#print axioms select
end PeelBoard
