import PortRecordStride

/-! Generate all leaf metadata in one pass over the endpoint bank.
There are two candidate leaves for every parent descriptor, including
the dark labels needed to make the record extent even. -/
namespace PortRecordStride
open Lean.Grind ParityCode ParityMachine PortChart

def advance : List Atom := [.inc 72,.inc 72,.inc 72,.inc 72]
def pair := single ;;ₚ single ;;ₚ block advance
def batch := loop (.le 74 70) pair

variable {F P : Type} {x y z : Ctrl F P} {p q l h i j n : Nat}
  [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P}

omit [DecidableEq F] [DecidableLE P] in
theorem stride (sc : Scalars P) (v : Prefix x y p q l h i j) (high : 100≤q) :
    Prefix x (after sc y advance) p q l h i (j+1) := by
  let z := after sc y advance
  have small : ∀ k, k≠72 → z.index k=y.index k := by
    intro k e
    simp only [z,advance,after,act,setI,put,ite_eq_right e]
  refine ⟨⟨fun k c d f a => (small _ (by omega)).trans (v.fixed.1 _ c d f a),
    v.fixed.2⟩,?_,v.low,v.qAt,v.lAt,?_,v.pAt⟩
  · intro k lt
    have e := v.done k lt
    exact ⟨(small _ (by unfold addr;omega)).trans e.slot,
      (small _ (by unfold addr;omega)).trans e.tree,
      (small _ (by unfold addr;omega)).trans e.item,e.price⟩
  change y.index 72+4 = _
  rw [v.hAt]
  omega

theorem pairRun (v : Prefix x y p q l h (2*i) i) (room : p+4*i+4≤q) :
    ∃ z, Runs sc u pair y z 42 ∧ Prefix x z p q l h (2*(i+1)) (i+1) := by
  obtain ⟨y₁,r,b⟩ := step (sc:=sc) (u:=u) v (by omega) (by unfold endpoint;omega)
  obtain ⟨y₂,s,c⟩ := step (sc:=sc) (u:=u) b (by omega) (by unfold endpoint;omega)
  refine ⟨_,r.seq (s.seq (straight sc u y₂ advance)),?_⟩
  rw [show 2*(i+1)=2*i+1+1 by omega]
  exact stride sc c (by have := v.low;omega)

structure Ready (x : Ctrl F P) (p q l h n : Nat) : Prop where
  pAt : x.index 73=p
  qAt : x.index 70=q
  lAt : x.index 71=l
  hAt : x.index 72=h
  stop : x.index 74=addr q (2*n)
  lo : 100≤p
  room : p+4*n≤q

theorem run (a : Ready x p q l h n) :
    ∃ z, Runs sc u batch x z (44*n+1) ∧ Prefix x z p q l h (2*n) n := by
  let I (k : Nat) (y : Ctrl F P) := Prefix x y p q l h (2*k) k
  have start : I 0 x := ⟨⟨fun _ _ _ _ _ => rfl,fun _ _ => rfl,rfl,rfl⟩,
    fun _ no => False.elim (by omega),a.lo,a.qAt,a.lAt,a.hAt,a.pAt⟩
  have ending (k : Nat) (y : Ctrl F P) (w : I k y) : y.index 74=addr q (2*n) := by
    have := a.lo
    have := a.room
    exact (w.fixed.1 _ (by omega) (by decide) (by decide) (by omega)).trans a.stop
  obtain ⟨z,r,w⟩ := iterate (sc:=sc) (u:=u) (n:=n) (k:=42) (d:=.le 74 70) (body:=pair)
    I start (fun k lt y v => ⟨by rw [test,ending k y v,v.qAt];unfold addr;omega,
      pairRun v (by have := a.room;omega)⟩)
    (fun y v => by rw [test,ending n y v,v.qAt];omega)
  exact ⟨z,r.mono (by omega),w⟩
#print axioms stride
#print axioms pairRun
#print axioms run

end PortRecordStride
