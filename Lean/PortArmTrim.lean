import PortArmDuo
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Operational longest common prefix by block id; compare the two
current physical owner pointers, not the raw label numbers. -/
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

theorem Cursor.move (c : Cursor T N x w) (low : 36<T) (f : Untouched x y 18 20) :
    Cursor T N y w := by
  have l := c.left.lo
  have r := c.right.lo
  unfold limit at l r
  exact ⟨c.left.move (f.same _ (by decide)) (f.same _ (by decide))
      (fun j h _=>f.same _ (by omega)),
    c.right.move (f.same _ (by decide)) (f.same _ (by decide))
      (fun j h _=>f.same _ (by omega)),
    (f.same _ (by decide)).trans c.i,(f.same _ (by decide)).trans c.j,
    c.fitI,c.fitJ,(f.same _ (by decide)).trans c.zero⟩

def stop := block [.lit 18 0]
def heads : List Atom := [.get 19 12,.get 19 19,.get 20 14,.get 20 20]
def compareHeads :=
  block heads ;;ₚ equal 19 20 (block advance) stop
def decideStep := fork (.le 13 12) stop (fork (.le 15 14) stop compareHeads)
def reduce := loop (.le 18 11) decideStep


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem headsRun (sc : Scalars P) (u : Input F P) (low : 36<T) (dir : Directory T N x s)
    (left : View T N x 12 13 (a::xs)) (right : View T N x 14 15 (b::ys)) :
    ∃ y, Runs sc u (block heads) x y 4 ∧ Untouched x y 18 20 ∧
      (y.index 19=y.index 20 ↔ s.g.block a=s.g.block b) := by
  let y := after sc x heads
  have l := left.fit a (by simp)
  have r := right.fit b (by simp)
  have lo := right.lo
  unfold limit at lo
  have m : Untouched x y 18 20 := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro j h;simp only [y,heads,after,act];repeat rw [set_ne _ _ (by omega)]
  have p : y.index 19=owner T N (s.g.block a) := by
    simp [y,heads,after,act,setI,put,left.pile.pop.1,show slot T a≠19 by unfold slot;omega,
      dir.slots.addr _ l]
  have q : y.index 20=owner T N (s.g.block b) := by
    simp [y,heads,after,act,setI,put,right.pile.pop.1,show x.index 14≠19 by omega,
      show slot T b≠19 by unfold slot;omega,show slot T b≠20 by unfold slot;omega,dir.slots.addr _ r]
  exact ⟨y,straight sc u _ _,m,by rw [p,q];unfold owner;omega⟩

theorem stopRun (sc : Scalars P) (u : Input F P) (low : 36<T) (c : Cursor T N x w) :
    ∃ y, Runs sc u stop x y 1 ∧ Untouched x y 18 20 ∧ Cursor T N y w ∧
      Runs sc u reduce y y 1 := by
  let y := setI x 18 0
  have m : Untouched x y 18 20 :=
    ⟨fun _ h=>set_ne _ _ (by omega),rfl,rfl,rfl⟩
  have e : test y (.le 18 11) := by rw [test,show y.index 18=0 from set_eq _ _ _];omega
  exact ⟨y,straight sc u x _,m,c.move low m,Runs.stop sc u e _⟩

theorem reduceRun (sc : Scalars P) (u : Input F P)
    (low : 36<T) (dir : Directory T N x s) (c : Cursor T N x ⟨i,j,xs,ys⟩)
    (flag : x.index 18=1) :
    ∃ y, Runs sc u reduce x y (18*xs.length+8) ∧ Untouched x y 11 20 ∧
       Cursor T N y (trim s.g.block i j xs ys) := by
  induction xs generalizing i j x ys with
  | nil =>
    have used : ¬test x (.le 18 11) := by rw [test,flag,c.zero];decide
    have done : test x (.le 13 12) := Nat.le_of_eq c.left.pile.len.symm
    obtain ⟨y,r,m,c',end'⟩ := stopRun sc u low c
    rw [trim] <;> try simp
    exact ⟨y,(Runs.again used (Runs.yes done r _) end').mono (by decide),
      ⟨fun _ h=>m.same _ (by omega),m.field,m.val,m.res⟩,c'⟩
  | cons a xs ih =>
    have used : ¬test x (.le 18 11) := by rw [test,flag,c.zero];decide
    have more : ¬test x (.le 13 12) := Nat.not_le.mpr (c.left.pile.pop.2.1)
    cases ys with
    | nil =>
      have done : test x (.le 15 14) := Nat.le_of_eq c.right.pile.len.symm
      obtain ⟨y,r,m,c',end'⟩ := stopRun sc u low c
      rw [trim] <;> try simp
      exact ⟨y,(Runs.again used (Runs.no more (Runs.yes done r _) _) end').mono (by simp),
        ⟨fun _ h=>m.same _ (by omega),m.field,m.val,m.res⟩,c'⟩
    | cons b ys =>
      have both : ¬test x (.le 15 14) := Nat.not_le.mpr (c.right.pile.pop.2.1)
      obtain ⟨v,read,m,eq⟩ := headsRun sc u low dir c.left c.right
      have o := c.move low m
      by_cases h : s.g.block a=s.g.block b
      · obtain ⟨mid,f,n,d,one⟩ := advanceRun sc u low o.left o.right
        have dir' : Directory T N mid s :=
          dir.copy (fun j l _=>(n.same _ (by omega)).trans (m.same _ (by omega)))
        obtain ⟨y,r,p,c'⟩ := ih dir' d one
        rw [trim,if_pos h]
        have e : Runs sc u decideStep x mid 16 :=
          Runs.no more (Runs.no both (read.seq (Runs.eq (eq.mpr h) f _)) _) _
        exact ⟨y,(Runs.again used e r).mono (by simp;omega),
          ⟨fun _ h=>(p.same _ h).trans ((n.same _ (by omega)).trans (m.same _ (by omega))),
            p.field.trans (n.field.trans m.field),p.val.trans (n.val.trans m.val),
            p.res.trans (n.res.trans m.res)⟩,c'⟩
      · obtain ⟨y,f,n,d,end'⟩ := stopRun sc u low o
        have e : Runs sc u decideStep x y 12 :=
          Runs.no more (Runs.no both (read.seq (Runs.ne (mt eq.mp h) f _)) _) _
        rw [trim,if_neg h]
        exact ⟨y,(Runs.again used e end').mono (by simp;omega),
          ⟨fun _ h=>(n.same _ (by omega)).trans (m.same _ (by omega)),
            n.field.trans m.field,n.val.trans m.val,n.res.trans m.res⟩,d⟩

#print axioms reduceRun
end Stack
end PortArm
