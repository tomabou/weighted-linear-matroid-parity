import PortRosterStem
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Source clips install no endpoints. Normal clips consume exactly
the orientation tested on the live matrix axes. Even stale selection
bits distinguish row from column. An out-of-range label is never read. -/
namespace PortRoster
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud PortPivot
open PortEvent hiding flags
open ParityPriceDigits (count)
open TensorBlocks (Table)
open StencilPort (header)
open StencilStartup (directory)
open StencilRelink (Buffer)
open PortChart.Replay (Untouched jumped hop hopRun)
set_option maxHeartbeats 480000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {x y z : Ctrl F P} {t : Table}
variable {R C : List Nat} {N i j : Nat}


namespace Stem
open Merge (Safe)
open Roles (Notice Growth)
open ForestLine.Executable (Shelf Clip)
variable {r : Roster} {p : Nat} {a : Shelf F} {d : Clip}

def encode : Option Nat → Nat
  | none => 0
  | some p => p+1

def amount (N : Nat) := rank N + 5

def inside (t : Table) := fork (.le 24 (header t)) (inspect t) (orient t false)
def cmd (t : Table) := block [.lit 11 0] ;;ₚ fork (.le 24 11) skip (inside t)

def mark (r : Roster) (a : Shelf F) (d : Clip) :=
  match d.stem with
  | none => r
  | some p => active r d.tip d.bud (decide (p∈a.rows))

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}


omit [DecidableEq F] in
theorem correct (h : Shows N r false a.rows a.cols) (fresh : a.Fresh d) :
    Shows N (mark r a d) false (a.applyClip d).rows (a.applyClip d).cols := by
  rw [mark,Shelf.applyClip]
  cases d.stem with
  | none => exact h
  | some p =>
    dsimp only
    split
    next m =>
      rw [decide_eq_true m]
      exact Growth.birth ⟨List.perm_middle,List.perm_middle,fresh.1,fresh.2.1,fresh.2.2⟩ h
    next m =>
      rw [decide_eq_false m]
      exact Growth.birth
        ⟨List.perm_middle,List.perm_middle,fresh.2.1,fresh.1,fresh.2.2.symm⟩ h

theorem insideRun (sc : Scalars P) (lay : Layout t u x) (e : Encoded t u r x)
    (all : Shows (64*u.n) r false a.rows a.cols) (range : ∀ i∈a.rows,i<64*u.n)
    (left : x.index 22=i) (right : x.index 23=j) (li : i<64*u.n) (lj : j<64*u.n)
    (m : x.index 24=p+1) :
    ∃ y, Runs sc u (inside t) x y (rank (64*u.n)+2) ∧ Safe t u x y ∧
      Encoded t u (active r i j (decide (p∈a.rows))) y := by
  by_cases hp : p<64*u.n
  · obtain ⟨y,z,f,g⟩ := inspectRun sc lay e left right li lj m hp
    have eq : Slot.rows false (r p)=decide (p∈a.rows) :=
      Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff];exact all.rows p hp)
    rw [eq] at g
    have yes : test x (.le 24 (header t)) := by rw [test,m,lay.dim];omega
    exact ⟨y,(Runs.yes yes z _).mono (by omega),f,g⟩
  have neg : p∉a.rows := fun h=>hp (range p h)
  rw [decide_eq_false neg]
  obtain ⟨y,z,f,g⟩ := orientRun sc lay e left right li lj false
  have no : ¬test x (.le 24 (header t)) := by rw [test,m,lay.dim];omega
  exact ⟨y,(Runs.no no z _).mono (by unfold rank;omega),f,g⟩

theorem run (sc : Scalars P) (lay : Layout t u x) (e : Encoded t u r x)
    (all : Shows (64*u.n) r false a.rows a.cols) (range : ∀ i∈a.rows,i<64*u.n)
    (m : x.index 24=encode d.stem) (left : x.index 22=d.tip) (right : x.index 23=d.bud)
    (li : d.tip<64*u.n) (lj : d.bud<64*u.n) (fresh : a.Fresh d) :
    ∃ y, Runs sc u (cmd t) x y (amount (64*u.n)) ∧ Safe t u x y ∧
      Encoded t u (mark r a d) y ∧
      Shows (64*u.n) (mark r a d) false (a.applyClip d).rows (a.applyClip d).cols := by
  let w := setI x 11 0
  have mov : Runs sc u (block [.lit 11 0]) x w 1 := straight sc u x _
  have f : Untouched x w 10 21 := ⟨fun _ h=>set_ne _ _ (by omega),rfl,rfl,rfl⟩
  have h : Safe t u x w := ⟨fun i l _=>f.same i l,f.field,f.val,f.res⟩
  have yes : w.index 11=0 := rfl
  have v : w.index 24=encode d.stem := m
  have done := correct all fresh
  cases hs : d.stem with
  | none =>
    rw [hs] at v
    have ok : test w (.le 24 11) := by rw [test,v,yes];decide
    refine ⟨w,(mov.seq (Runs.yes ok (Runs.skip sc u w) _)).mono (by unfold amount;omega),h,?_,done⟩
    rw [mark,hs];exact e.scratch f
  | some p =>
    rw [hs,encode] at v
    have ok : ¬test w (.le 24 11) := by rw [test,v,yes];omega
    obtain ⟨y,q,g,data⟩ := insideRun sc (h.frame.layout lay) (e.scratch f) all range
      (show w.index 22=d.tip from left) (show w.index 23=d.bud from right) li lj v
    refine ⟨y,(mov.seq (Runs.no ok q _)).mono (by unfold amount;omega),h.trans g,?_,done⟩
    rw [mark,hs];exact data

#print axioms correct
#print axioms run
end Stem
end PortRoster
