import PortSeedCold

/-! A physical scan across both classes. Save and restore the caller's
low sender register once, rather than charging a spill per packet. -/
namespace PortSeedPair
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortRecordArena (Zone)
set_option maxHeartbeats 1400000

variable {F P : Type} {x y z : Ctrl F P} {n R i j k p m : Nat}
  {xs ys : List Nat} {s : Bool} {g : Zone}

structure Rows (x : Ctrl F P) (g : Zone) (tails : Bool → Bool → Nat)
    (xs ys : List Nat) : Prop where
  left : Pack x g.Q g.leaf g.desc g.p (tails true true) (tails false true) true xs
  right : Pack x (g.Q+12*xs.length) (g.leaf+2*xs.length) (g.desc+4*xs.length)
    g.p (tails true false) (tails false false) false ys

def swap : List Atom := [.mov 96 50,.mov 59 71,.mov 71 72,.mov 72 59]
def sweep := block swap ;;ₚ issue true ;;ₚ issue false ;;ₚ block [.mov 50 96]

theorem Strip.change (a : Strip x m s xs) (h : y.index 70=x.index 70)
    (k : ∀ i, (i<50 ∨ 100≤i) → i<x.index 70 → y.index i=x.index i) :
    Strip y m s xs := by
  have l := a.low
  have u := a.room
  have len := a.length
  have lo : beginReg s<50 := by cases s <;> decide
  have hi : stopReg s<50 := by cases s <;> decide
  have b := k _ (.inl lo) (by omega)
  have e := k _ (.inl hi) (by omega)
  refine ⟨?_,by omega,by omega,by omega,a.high,a.sorted⟩
  rw [b]
  exact a.block.copy (fun _ j v => k _ (by omega) (by omega))

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem sweepRun (sc : Scalars P) (u : Input F P) (a : Strip x m true xs)
    (b : Strip x m false ys) (boot : Preset g x) (base : x.index 23=g.p) :
    ∃ y, Runs sc u sweep x y (10*m+55*(xs.length+ys.length)+15) ∧
      Frame x y g.Q (g.Q+12*(xs.length+ys.length)) fixed ∧
      Rows y g (fun d r => x.index (root d r)) xs ys := by
  let w := after sc x swap
  have h : w.index 70=x.index 70 := rfl
  have src : w.index 23=g.p := base
  have keep (i) (j : i≠59) (e : i≠71) (f : i≠72) (n : i≠96) : w.index i=x.index i := by
    simp [w,swap,after,act,setI,put,j,e,f,n]
  have carry (i) (l : i<50 ∨ 100≤i) (_m : i<x.index 70) : w.index i=x.index i :=
    keep _ (by omega) (by omega) (by omega) (by omega)
  have lo := boot.sep.levels
  have q : w.index 70=g.Q := boot.lane
  have leaf : w.index 72=g.leaf := boot.start
  have tip : w.index 71=g.desc := boot.desc
  obtain ⟨v,r,c⟩ := issueRun sc u (a.change h carry) src
  have p : v.index 23=g.p := (c.keep _ (by unfold plain;decide) (by omega)).trans src
  obtain ⟨z,k,d⟩ := issueRun sc u ((b.change h carry).next c) p
  obtain ⟨f,j,l⟩ := c.join d (by omega)
  have val (a b) : w.index (root a b)=x.index (root a b) := by
    have := rootBounds a b
    exact keep _ (by omega) (by omega) (by omega) (by omega)
  rw [q] at f
  rw [q,leaf,tip,val,val] at j l
  let y := setI z 50 (z.index 96)
  have step (i : Nat) (b : 100≤i) : y.index i=z.index i := set_ne _ _ (by omega)
  refine ⟨y,((straight sc u x swap).seq (r.seq (k.seq (straight sc u z [.mov 50 96])))).mono
      (by change 4+(_+(_+1))≤_;omega),
    ⟨?_,f.val,f.field,f.res⟩,
    j.copy (fun _ m _ => step _ (by omega)),l.copy (fun _ m _=>step _ (by omega))⟩
  intro i a o
  by_cases eq : i=50
  · subst i
    exact (f.keep 96 (by unfold plain;decide) (by omega)).trans (show w.index 96=x.index 50 from rfl)
  unfold fixed at a
  exact (set_ne _ _ eq).trans ((f.keep _ (by unfold plain;omega) o).trans
    (keep _ (by omega) (by omega) (by omega) (by omega)))

#print axioms Strip.change
#print axioms sweepRun

end PortSeedPair
