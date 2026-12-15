import WordGaugeScanFull
import WordGaugePresence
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

open WordOrbit.Address (axes)
variable {loss : Option Nat} {v : Nat}

def Present (h : Mem b) (N : Nat) (xs : List Nat) :=
  ∀i<N,get h .gram 8 3 i=if i∈xs then 1 else 0

theorem Present.same {xs ys : List Nat} (a : Present h N xs) (e : xs.Perm ys) :
    Present h N ys:=by intro i hi;simp only [a _ hi,e.mem_iff]
theorem Present.alive {xs : List Nat} (a : Present h N xs) (e : g.desk.shelf.axes.Perm xs) :
    Scan.alive h N g:=a.same e.symm

def gate (z : Nat) : Expr := .add (.load .gram (lit 2) (.reg .ti) (lit z)) (.reg .scale)
def set (v : Nat) : Cmd := .both (.store .gram (lit 8) (lit 3) (gate 0) (lit v))
  (.store .gram (lit 8) (lit 3) (gate 1) (lit v))

theorem endpoint (c : Const ρ) (sk : atReg ρ .ti k)
    (d : get h .gram 2 k j=dir i) (sj : j≤1) :
    Eval h ρ (gate j) i (5+1+(1+2*j)+1+1+1) ∧ Small b i := by
  have e:=Eval.load (a:=.gram) (c.literal (h:=h) (2:Nat) (by decide)) (var_read sk) (c.literal j (by omega))
  have f : Fits b (dir i):=by rw [←d];exact Subtype.property _
  have small : Small b i:=Small.down (show Small b (dir i) from f) (by unfold dir;omega)
  rw [d] at e
  have z : (dir i:Int) + -1=i:=by unfold dir;omega
  have fit:=show Fits b ((dir i:Int) + -1) from by rw [z];exact nat_fits small
  have run:=Eval.add e (var_read c.neg) fit
  rw [z] at run
  exact ⟨run,small⟩

def cost (v : Nat) := (17+7+10+(1+2*v)+1)+(17+7+12+(1+2*v)+1)
theorem toggle (c : Const ρ) (sk : atReg ρ .ti k) (idx : Index h N w) (m : k∈w.cs) (room : Small b N)
    (l : v≤1) :
    ∃out,Exec h ρ (set v) out (cost v) ∧ Frame h out 8 3 ∧
      ∀i<N,get out .gram 8 3 i=if i=(w.link k).1 ∨ i=(w.link k).2 then (v:Int) else get h .gram 8 3 i := by
  have e:=idx.first _ m
  obtain ⟨first,s₁⟩:=endpoint c sk e (by decide)
  let y:=put h .gram 8 3 (w.link k).1 v
  have fr : Frame h y 8 3:=Frame.id.put _ _
  have t : get y .gram 2 k 1=dir (w.link k).2:=
    (fr.gr 2 (c.space.down (by decide)) _ sk.small (.inl (by decide)) _).trans (idx.last _ m)
  obtain ⟨last,s₂⟩:=endpoint c sk t (by decide)
  have fit : Fits b (v:Int):=c.fits (by omega)
  refine ⟨_,.both (.store (c.literal _ (by decide)) (c.literal _ (by decide)) first (c.literal _ (by omega)))
    (.store (c.literal _ (by decide)) (c.literal _ (by decide)) last (c.literal _ (by omega))),fr.put _ _,?_⟩
  intro i mi
  have si := room.down (Nat.le_of_lt mi)
  rw [read_put _ _ _ (c.space.down (by decide)) (c.space.down (by decide)) si _ _ _ fit]
  rw [read_put _ _ _ (c.space.down (by decide)) (c.space.down (by decide)) si _ _ _ fit]
  grind

theorem Index.keep {p j : Nat} (idx : Index h N w) (f : Frame h out p j)
    (slots : ∀k∈w.cs,Small b k) (room : Small b 8) (off : 2≠p ∧ 7≠p) : Index out N w :=
  ⟨fun k m=>(f.gr _ (room.down (by decide)) _ (slots _ m) (.inl off.1) _).trans (idx.first _ m),
    fun k m=>(f.gr _ (room.down (by decide)) _ (slots _ m) (.inl off.1) _).trans (idx.last _ m),
    fun k m i l=>(f.gr _ (room.down (by decide)) _ (slots _ m) (.inl off.2) _).trans (idx.bits _ m _ l)⟩

theorem release (a : Ready sc u x) (c : Const ρ) (sk : atReg ρ .ti k)
    (idx : Index h N x.book) (present : Present h N (axes x)) (m : k∈x.book.cs) (room : Small b N) :
    ∃out,Exec h ρ (set 0) out 74 ∧ Frame h out 8 3 ∧
      Present out N (domain u x.book (rest x.book.cs (some k))) := by
  obtain ⟨out,r,f,bits⟩:=toggle c sk idx m room (v:=0) (by decide)
  refine ⟨out,r,f,?_⟩
  intro i mi
  simp only [bits _ mi,present _ mi,WordOrbit.Stamp.rest,WordOrbit.Stamp.active a m]
  unfold axes;grind

theorem attach (a : Ready sc u y) (c : Const ρ) (p : Patch w y.book loss (some g))
    (sk : atReg ρ .ti (slot w loss)) (idx : Index h N y.book)
    (present : Present h N (domain u w (rest w.cs loss))) (room : Small b N) :
    ∃out,Exec h ρ (set 1) out 78 ∧ Frame h out 8 3 ∧ Present out N (axes y) := by
  obtain ⟨out,r,f,bits⟩:=toggle c sk idx p.new room (v:=1) (by decide)
  refine ⟨out,r,f,?_⟩
  intro i mi
  unfold axes
  simp only [bits _ mi,present _ mi,(full a).mem_iff,afterAdd p,(p.born _ rfl).2]
  grind
#print axioms release
#print axioms attach
end WordRAM.Native.Low32.Chrono
