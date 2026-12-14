import PortSeedSkip

/-! Physical padding is not a logical convenience: all padded leaf
headers are filled with the real pointer for endpoint zero and have
zero head and tail, and all parent pointers are installed. -/
namespace PortSeedPair
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortRecordArena (Zone)
open PortRecordScale (width Local)
set_option maxHeartbeats 1600000

variable {F P : Type} {x y z : Ctrl F P} {n R i j k m p : Nat} {xs ys : List Nat}
    {g : Zone}

def pads (y : Ctrl F P) (g : Zone) (m i : Nat) :=
  ∀ j, m≤j → j<i → Both y (g.Q+12*j) (g.leaf+2*j) (g.desc+4*j) g.p 0 0 true

theorem pads.copy (h : pads y g m i)
    (k : ∀ j,g.Q+12*m≤j → j<g.Q+12*i → z.index j=y.index j) :
    pads z g m i :=
  fun j l r => (h j l r).copy (fun _ _ _=>k _ (by omega) (by omega))

structure Fill (x y : Ctrl F P) (g : Zone) (m i : Nat) : Prop
    extends Frame x y (g.Q+12*m) (g.Q+12*i) plain where
  data : pads y g m i
  q : y.index 70=g.Q+12*i
  desc : y.index 71=g.desc+4*i
  leaf : y.index 72=g.leaf+2*i
  current : y.index 75=i
  limit : y.index 76=2^g.d
  sender : y.index 77=g.p
  first : y.index 81=0
  second : y.index 83=0

theorem Prefix.fill (a : Prefix x y g m) : Fill y y g m m :=
  ⟨⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩,
    fun _ _ _=>by omega,a.q,a.desc,a.leaf,a.current,a.limit,a.sender,a.first,a.second⟩

theorem Fill.advance (a : Fill x y g m i) (l : m≤i) (lo : 100≤g.Q)
    (d : Double y z true) : Fill x z g m (i+1) := by
  have f := d.toFrame
  rw [a.q,show g.Q+12*i+12=g.Q+12*(i+1) by omega] at f
  have fresh := d.data
  change Both z _ _ _ _ (y.index 81) (y.index 83) true at fresh
  rw [a.q,a.leaf,a.desc,a.sender,a.first,a.second] at fresh
  have previous : pads z g m i := a.data.copy (fun _ b c =>
    f.keep _ (by unfold plain;omega) (by omega))
  have pres (k) (e : 80≤k) (u : k<84) :=
    f.keep k (by unfold plain;omega) (by omega)
  refine ⟨a.toFrame.join f (by omega) (by omega),?_,?_,?_,?_,
    d.current.trans (congrArg Nat.succ a.current),d.stop.trans a.limit,
    d.ptr.trans a.sender,(pres 81 (by decide) (by decide)).trans a.first,
    (pres 83 (by decide) (by decide)).trans a.second⟩
  · intro j r p
    by_cases eq : j=i
    · subst j;exact fresh
    exact previous _ r (by omega)
  · rw [d.pos,a.q];omega
  · rw [d.parent,a.desc];omega
  rw [d.leaf,a.leaf];omega

def writePad := loop (.le 76 75) (pair true) ;;ₚ block [.mov 50 96]
def pad := skipPad ;;ₚ writePad

structure Filled (x y : Ctrl F P) (g : Zone) (m : Nat) : Prop
    extends Frame x y (g.Q+12*m) (g.Q+12*2^g.d) fixed where
  base : y.index 80=g.Q
  stop : y.index 82=g.Q+12*m
  total : y.index 70=g.Q+12*2^g.d
  data : pads y g m (2^g.d)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem writeRun (sc : Scalars P) (u : Input F P)
    (a : Prefix x y g m) (stop : y.index 82=y.index 70)
    (lo : 100≤g.Q) (b : m≤2^g.d) :
    ∃ z, Runs sc u writePad y z (53*(2^g.d-m)+2) ∧ Filled x z g m := by
  obtain ⟨w,s,c⟩ := iterate (sc:=sc) (u:=u) (body:=pair true) (d:=.le 76 75)
    (n:=2^g.d-m) (k:=51) (fun i z => Fill y z g m (m+i)) a.fill
    (fun i lt f q => by
      obtain ⟨z,r,d⟩ := pairRun sc u true (x:=f) (by rw [q.q];omega)
      exact ⟨by rw [test,q.limit,q.current];omega,z,r,q.advance (by omega) lo d⟩)
    (fun f q => by rw [test,q.limit,q.current];omega)
  rw [Nat.add_sub_of_le b] at c
  let z := setI w 50 (w.index 96)
  have fixWord (j : Nat) (h : j≠50) : z.index j=w.index j := set_ne _ _ h
  have at80 : y.index 80=g.Q := a.base
  have at82 : y.index 82=g.Q+12*m := stop.trans a.q
  refine ⟨z,(s.seq (straight sc u w [.mov 50 96])).mono
    (by change (2^g.d-m)*(51+2)+1+1≤_;omega),
    ⟨?_,c.val.trans a.value,c.field.trans a.field,c.res.trans a.result⟩,
    (c.keep 80 (by unfold plain;decide) (by omega)).trans at80,
    (c.keep 82 (by unfold plain;decide) (by omega)).trans at82,
    c.q,c.data.copy (fun _ _ _=>fixWord _ (by omega))⟩
  intro i h e
  by_cases eq : i=50
  · subst i
    exact (c.keep 96 (by unfold plain;decide) (by omega)).trans a.save
  unfold fixed at h
  exact (fixWord _ eq).trans ((c.keep _ (by unfold plain;omega) e).trans (a.keep _ (by omega)))

#print axioms pads.copy
#print axioms Prefix.fill
#print axioms Fill.advance
#print axioms writeRun

end PortSeedPair
