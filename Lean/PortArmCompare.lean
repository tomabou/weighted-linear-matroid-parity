import PortArmDraw
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Compare the two actual root owners, not the raw labels at their tips.
The cursor on both untrimmed paths remains intact for the unequal-root
branch; the equality bit goes in ix18 while ix11 is zero. -/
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

variable {w : Cutout}

abbrev rootPair (v : Desk F P) (i j : Nat) : Cutout :=
  ⟨(v.trackAt i).1,(v.trackAt j).1,(v.trackAt i).2,(v.trackAt j).2⟩

def compareRoots :=
  block [.get 19 16,.get 20 17] ;;ₚ equal 19 20 (block [.lit 18 1]) (block [.lit 18 0])

def checkRoots := duo ;;ₚ compareRoots

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem compareRun (sc : Scalars P) (u : Input F P) (low : 36<T)
    (dir : Directory T N x s) (c : Cursor T N x w) :
    ∃ y, Runs sc u compareRoots x y 8 ∧ Untouched x y 18 20 ∧
      Cursor T N y w ∧ y.index 18=(if s.g.block w.i=s.g.block w.j then 1 else 0) := by
  let v := after sc x [.get 19 16,.get 20 17]
  have e : Runs sc u (block [.get 19 16,.get 20 17]) x v 2 := straight sc u x _
  have a : v.index 19=owner T N (s.g.block w.i) := by
    simp [v,after,act,setI,put,c.i,dir.slots.addr _ c.fitI]
  have b : v.index 20=owner T N (s.g.block w.j) := by
    simp [v,after,act,setI,put,c.j,show slot T w.j≠19 by unfold slot;omega,dir.slots.addr _ c.fitJ]
  have eq : v.index 19=v.index 20 ↔ s.g.block w.i=s.g.block w.j := by
    rw [a,b];unfold owner;omega
  let bit := if s.g.block w.i=s.g.block w.j then 1 else 0
  let y := setI v 18 bit
  have m : Untouched x y 18 20 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro j h;simp only [y,v,after,act];repeat rw [set_ne _ _ (by omega)]
  refine ⟨y,?_,m,c.move low m,set_eq _ _ _⟩
  by_cases same : s.g.block w.i=s.g.block w.j
  · simp only [y,bit,if_pos same]
    exact (e.seq (Runs.eq (eq.mpr same) (straight sc u v [.lit 18 1]) _)).mono (by decide)
  · simp only [y,bit,if_neg same]
    exact (e.seq (Runs.ne (mt eq.mp same) (straight sc u v [.lit 18 0]) _)).mono (by decide)

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : Desk F P} {sc : Scalars P}

theorem checkRun (u : Input F P) (live : v.LiveState sc) (hit : v.meet=some (i,j))
    (fit : ∀ l∈v.shelf.axes,l<N) (low : 36<T) (base : x.index 12=T) (dim : x.index 1=N)
    (dir : Directory T N x v.s) (i₀ : x.index 30=i) (j₀ : x.index 31=j) :
    ∃ y,Runs sc u checkRoots x y (46*N+35) ∧ Keep x y 10 36 (limit T N) (T+8*N) ∧
      Cursor T N y (rootPair v i j) ∧
      y.index 18=(if v.ancestorAt i=v.ancestorAt j then 1 else 0) := by
  obtain ⟨_,mi,mj⟩ := (live.found hit).1
  obtain ⟨m,e,f,c,_⟩ := duoRun sc u low base dim dir i₀ j₀
    (fit _ (live.live mi)) (fit _ (live.live mj)) (journey live fit mi) (journey live fit mj)
  obtain ⟨y,p,g,d,b⟩ := compareRun sc u low (f.directory low (Nat.le_refl _) dir) c
  exact ⟨y,(e.seq p).mono (by omega),f.trans (Keep.small g (by decide) (by decide) _ _),d,b⟩

#print axioms compareRun
#print axioms checkRun
end Stack
end PortArm
