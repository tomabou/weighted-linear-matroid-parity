import PortSeedRoots

/-! The two strictly increasing raw sender subarrays are scanned
separately; only the label finger is reset between them. -/
namespace PortSeedPair
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortLaunch.Records (ptr)
open PeelArray (Block)
set_option maxHeartbeats 1200000

variable {F P : Type} {x y z : Ctrl F P} {p q a b c d m j k : Nat}
  {r s : Bool} {xs ys : List Nat}

def beginReg (row : Bool) := if row then 27 else 29
def stopReg (row : Bool) := if row then 28 else 30
def rewind (row : Bool) : List Atom :=
  [.mov 75 (beginReg row),.mov 76 (stopReg row),.mov 77 23,.lit 78 0]
def issue (row : Bool) := block (rewind row) ;;ₚ pass row

structure Strip (x : Ctrl F P) (m : Nat) (row : Bool) (xs : List Nat) : Prop where
  block : Block x.index (x.index (beginReg row)) xs
  length : x.index (beginReg row)+xs.length=x.index (stopReg row)
  low : 100≤x.index (beginReg row)
  room : x.index (stopReg row)≤x.index 70
  high : ∀ i∈xs,i≤m
  sorted : xs.Pairwise (· < ·)

theorem Strip.next (h : Strip x m r xs) (g : Sweep x y p s ys) :
    Strip y m r xs := by
  have lo := h.low
  have hi := h.room
  have size := h.length
  have b : beginReg r<50 := by cases r <;> decide
  have e : stopReg r<50 := by cases r <;> decide
  have u := g.keep _ (.inl b) (.inl (by omega))
  have v := g.keep _ (.inl e) (.inl (by omega))
  refine ⟨?_,by omega,by omega,by rw [v,g.pos];omega,h.high,h.sorted⟩
  rw [u]
  exact h.block.copy (fun _ a b => g.keep _ (by unfold plain;omega) (by omega))

theorem Sweep.join (a : Sweep x y p true xs) (b : Sweep y z p false ys)
    (low : 100≤x.index 70) :
    Frame x z (x.index 70) (x.index 70+12*(xs.length+ys.length)) plain ∧
    Pack z (x.index 70) (x.index 72) (x.index 71) p (x.index (root true true))
      (x.index (root false true)) true xs ∧
    Pack z (x.index 70+12*xs.length) (x.index 72+2*xs.length) (x.index 71+4*xs.length)
      p (x.index (root true false)) (x.index (root false false)) false ys := by
  have e := a.pos
  have p := a.toFrame
  rw [←e] at p
  have total : x.index 70+12*(xs.length+ys.length)=y.index 70+12*ys.length := by omega
  have old (d) : y.index (root d false)=x.index (root d false) := by
    have := rootBounds d false
    exact p.keep _ (by unfold plain;omega) (by omega)
  have right := b.data
  rw [a.pos,a.leaf,a.parent,old,old] at right
  refine ⟨by rw [total];exact p.join b.toFrame (by omega) (by omega),?_,right⟩
  exact a.data.copy (fun _ l h => b.keep _ (by unfold plain;omega) (by omega))

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem issueRun (sc : Scalars P) (u : Input F P)
    (h : Strip x m r xs) (base : x.index 23=p) :
    ∃ y, Runs sc u (issue r) x y (5*m+55*xs.length+5) ∧ Sweep x y p r xs := by
  let w := after sc x (rewind r)
  have keep (i : Nat) (b : i<75 ∨ 78<i) : w.index i=x.index i := by
    simp [w,rewind,after,act,setI,put,show i≠75 by omega,show i≠76 by omega,
      show i≠77 by omega,show i≠78 by omega]
  have t : w.index 75=x.index (beginReg r) := rfl
  have e : w.index 76=x.index (stopReg r) := by cases r <;> rfl
  have pos : w.index 77=ptr p (w.index 78) := base
  have len : w.index 75+xs.length=w.index 76 := by rw [t,e,h.length]
  have lo : 100≤w.index 75 := h.low
  have list : Block w.index (w.index 75) xs :=
    h.block.copy (fun _ a _ => keep _ (by have := h.low;omega))
  obtain ⟨y,k,g⟩ := passRun sc u r list len lo (by rw [e];exact h.room)
    pos (fun _ _ => Nat.zero_le _) h.high h.sorted
  have old (a) : w.index (root a r)=x.index (root a r) := by
    have := rootBounds a r
    exact keep _ (by omega)
  have data := g.data
  rw [old,old] at data
  refine ⟨y,((straight sc u x (rewind r)).seq k).mono
    (by change 4+(5*(m-0)+_+1)≤_;omega),⟨?_,g.val,g.field,g.res⟩,
    data,g.pos,g.leaf,g.parent⟩
  intro i a b
  exact (g.keep _ a b).trans (keep _ (by unfold plain at a;omega))

#print axioms Strip.next
#print axioms Sweep.join
#print axioms issueRun

end PortSeedPair
