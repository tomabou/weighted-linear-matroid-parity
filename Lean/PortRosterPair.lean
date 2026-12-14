import PortRosterRoles
import PortRosterSorted
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A one-site physical edit: slots at registers 22 and 23, zero for
retirement / one for insertion at 24. The program is fixed, including
its branch on that tag; the two slot numbers are read at runtime. -/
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

namespace Roles
open Merge (Safe)
variable {r : Roster} {k : Nat} {e : Notice} {S T : List Nat}

def branch (t : Table) (b : Bool) := double t (leftClass b) (rightClass b)
def cmd (t : Table) := block [.lit 11 0] ;;ₚ fork (.le 24 11) (branch t false) (branch t true)
def charge (N : Nat) := 2*fee N+3

structure Args (x : Ctrl F P) (e : Notice) : Prop where
  row : x.index 22=e.row
  col : x.index 23=e.col
  tag : x.index 24=e.add.toNat

def Small (N : Nat) (e : Notice) := e.row<N ∧ e.col<N

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P}

theorem single (sc : Scalars P) (f : Slot → Slot) (h : Layout t u x) (v : Encoded t u r x)
    (l : 22≤k) (arg : x.index k=j) (hj : j<64*u.n) :
    ∃ y, Runs sc u (event t k f) x y (fee (64*u.n)) ∧ Safe t u x y ∧
      Encoded t u (edit r j f) y := by
  obtain ⟨a,p,g,b⟩ := prepRun sc h
  let w := setI a 13 (a.index k)
  have q : Runs sc u (block [.mov 13 k]) a w 1 := straight sc u a _
  have keep : Untouched x w 10 21 := by
    exact ⟨fun i hi=>(set_ne a _ (show i≠13 by omega)).trans (g.same i hi),
      g.field,g.val,g.res⟩
  have keyW : Keys w := ⟨b.zero,b.one,b.two,b.three⟩
  have reg : w.index 13=j := (g.same k (by omega)).trans arg
  obtain ⟨z,s,a,d⟩ := changeRun sc f (v.scratch keep) keyW b.memory reg hj
  refine ⟨z,(p.seq (q.seq s)).mono (by unfold fee;omega),
    ⟨?_,a.field.trans keep.field,a.val.trans keep.val,a.res.trans keep.res⟩,d⟩
  intro i low high
  exact (a.same i (by omega) (by omega) (by omega) (by omega)).trans (keep.same i low)

theorem branchRun (sc : Scalars P) (h : Layout t u x) (v : Encoded t u r x)
    (a : Args x e) (l : Small (64*u.n) e) :
    ∃ y, Runs sc u (branch t e.add) x y (2*fee (64*u.n)) ∧ Safe t u x y ∧
      Encoded t u (e.apply r) y := by
  obtain ⟨w,p,f,b⟩ := single sc (leftClass e.add) h v (by decide) a.row l.1
  obtain ⟨y,q,g,d⟩ := single sc (rightClass e.add) (f.frame.layout h) b (by decide : 22≤23)
    ((f.frame.arg (by decide) (by decide)).trans a.col) l.2
  exact ⟨y,(p.seq q).mono (by omega),f.trans g,d⟩

theorem invoke (sc : Scalars P) (h : Layout t u x) (v : Encoded t u r x)
    (a : Args x e) (l : Small (64*u.n) e) :
    ∃ y, Runs sc u (cmd t) x y (charge (64*u.n)) ∧ Safe t u x y ∧
      Encoded t u (e.apply r) y := by
  let w := setI x 11 0
  have p : Runs sc u (block [.lit 11 0]) x w 1 := straight sc u x _
  have g : Untouched x w 10 21 := ⟨fun _ hi=>set_ne _ _ (by omega),rfl,rfl,rfl⟩
  have f : Safe t u x w := ⟨fun _ b _=>g.same _ b,rfl,rfl,rfl⟩
  have ready : Args w e := ⟨a.row,a.col,a.tag⟩
  obtain ⟨y,q,b,d⟩ := branchRun sc (f.frame.layout h) (v.scratch g) ready l
  refine ⟨y,?_,f.trans b,d⟩
  have zero : w.index 11=0 := rfl
  cases eq : e.add with
  | false =>
    rw [eq] at q
    have z : test w (.le 24 11) := by rw [test,ready.tag,eq,zero];decide
    exact (p.seq (Runs.yes z q (branch t true))).mono (by unfold charge;omega)
  | true =>
    rw [eq] at q
    have z : ¬test w (.le 24 11) := by rw [test,ready.tag,eq,zero];decide
    exact (p.seq (Runs.no z q (branch t false))).mono (by unfold charge;omega)

theorem install (sc : Scalars P) (h : Layout t u x) (v : Encoded t u r x)
    (a : Args x e) (l : Small (64*u.n) e)
    (old : Shows (64*u.n) r false R C) (m : Change e R C S T) :
    ∃ y, Runs sc u (cmd t) x y (charge (64*u.n)) ∧ Safe t u x y ∧
      Layout t u y ∧ Encoded t u (e.apply r) y ∧ Shows (64*u.n) (e.apply r) false S T := by
  obtain ⟨y,p,f,b⟩ := invoke sc h v a l
  exact ⟨y,p,f,f.frame.layout h,b,m.correct old⟩

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem bounded (hn : 0<u.n) : charge (64*u.n)≤259*((64*u.n)*FiveBound.width u.n) := by
  have := price hn
  have := Nat.le_mul_of_pos_right (64*u.n) (FiveBound.width_pos hn)
  unfold charge;omega

#print axioms invoke
#print axioms install
#print axioms bounded
end Roles
end PortRoster
