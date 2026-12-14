import PortArmTrim
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The surviving owner need not be the receiver: on an empty left
arm it is the *last* right label, whereas the gate comes from the first.
If the two outgoing labels on the common block differ, retain that
block even when it has a predecessor. -/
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

def common := block [.mov 26 16,.mov 27 16]
def firstLeft := block [.get 26 12,.mov 27 26]
def fromRight := block [.mov 26 15,.dec 26,.get 26 26,.get 27 14]
def pick := equal 16 17 (fork (.le 13 12) fromRight firstLeft) common

structure Choice (T N : Nat) (x : Ctrl F P) (s : Book P) (w : Cutout) : Prop where
  tip : ∃ k, k<N ∧ s.tipKey w=s.g.block k ∧ x.index 26=slot T k
  neck : w.neck<N
  link : x.index 27=slot T w.neck


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem pickRun (sc : Scalars P) (u : Input F P) (s : Book P)
    (low : 36<T) (c : Cursor T N x w) (ne : 0<w.xs.length+w.ys.length) :
    ∃ y, Runs sc u pick x y 7 ∧ Untouched x y 26 27 ∧ Choice T N y s w := by
  have eq : x.index 16=x.index 17 ↔ w.i=w.j := by rw [c.i,c.j];unfold slot;omega
  by_cases same : w.i=w.j
  · cases a : w.xs with
    | nil =>
      cases r : w.ys.reverse with
      | nil => simp at r; simp [a,r] at ne
      | cons h hs =>
        have app : w.ys=hs.reverse++[h] := by simpa using (congrArg List.reverse r)
        have l := c.left.pile
        rw [a] at l
        have done : test x (.le 13 12) := Nat.le_of_eq l.len.symm
        have p := c.right.pile
        rw [app] at p
        have hk := c.right.fit h (by rw [app];simp)
        let y := after sc x [.mov 26 15,.dec 26,.get 26 26,.get 27 14]
        have frame : Untouched x y 26 27 := by
          refine ⟨?_,rfl,rfl,rfl⟩
          intro j hj;simp only [y,after,act];repeat rw [set_ne _ _ (by omega)]
        have lo := c.right.lo
        have lt : x.index 14<x.index 15 := by have := p.len; simp at this;omega
        unfold limit at lo
        have tip : y.index 26=slot T h := by
          simp [y,after,act,setI,put,show x.index 15-1≠26 by omega,p.last]
        have start : ∃ r rs,w.ys=r::rs := by
          cases hy : w.ys with
          | nil => simp [hy] at r
          | cons x xs => exact ⟨_,_,rfl⟩
        obtain ⟨d,ds,hd⟩ := start
        have n : w.neck=d := by simp [Cutout.neck,same,a,hd]
        have f := c.right.pile
        rw [hd] at f
        have neck : y.index 27=slot T w.neck := by
          simp [y,after,act,setI,put,show x.index 14≠26 by omega,f.pop.1,n]
        have run : Runs sc u fromRight x y 4 := straight sc u _ _
        refine ⟨y,Runs.eq (eq.mpr same) (Runs.yes done run _) _,frame,⟨⟨h,hk,?_,tip⟩,
          n ▸ c.right.fit d (by rw [hd];simp),neck⟩⟩
        simp [Book.tipKey,Cutout.leader,Cutout.keys,same,a,r]
    | cons h hs =>
      have p := c.left.pile
      rw [a] at p
      have more : ¬test x (.le 13 12) := Nat.not_le.mpr p.pop.2.1
      let y := after sc x [.get 26 12,.mov 27 26]
      have run : Runs sc u firstLeft x y 2 := straight sc u _ _
      have tall := c.left.fit h (by rw [a];simp)
      have n : w.neck=h := by simp [Cutout.neck,same,a]
      refine ⟨y,(Runs.eq (eq.mpr same) (Runs.no more run _) _).mono (by decide),
        ⟨?_,rfl,rfl,rfl⟩,⟨⟨h,tall,?_,?_⟩,by rw [n];exact tall,?_⟩⟩
      · intro j hj;simp only [y,after,act]; repeat rw [set_ne _ _ (by omega)]
      · simp [Book.tipKey,Cutout.leader,Cutout.keys,same,a]
      · simp [y,after,act,setI,put,p.pop.1]
      · simp [y,after,act,setI,put,p.pop.1,n]
  · let y := after sc x [.mov 26 16,.mov 27 16]
    have run : Runs sc u common x y 2 := straight sc u _ _
    have n : w.neck=w.i := by simp [Cutout.neck,same]
    refine ⟨y,(Runs.ne (mt eq.mp same) run _).mono (by decide),⟨?_,rfl,rfl,rfl⟩,
      ⟨⟨w.i,c.fitI,?_,?_⟩,by rw [n];exact c.fitI,?_⟩⟩
    · intro j hj;simp only [y,after,act]; repeat rw [set_ne _ _ (by omega)]
    · simp [Book.tipKey,Cutout.leader,Cutout.keys,same]
    · simp [y,after,act,setI,put,c.i]
    · simp [y,after,act,setI,put,c.i,n]

#print axioms pickRun
end Stack
end PortArm
