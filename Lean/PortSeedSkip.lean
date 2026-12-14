import PortSeedKeep

/-! Recover the first unused leaf without an oracle or an assumed
last cursor. The row and column input arrays are contiguous, so this
takes one twelve-word stride per retained sender. -/
namespace PortSeedPair
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortRecordArena (Zone)
open PortRecordScale (width Local)
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable {F P : Type} {x y z : Ctrl F P} {n R i j k p : Nat} {xs ys : List Nat}
    {g : Zone}

def introPad : List Atom := [.mov 96 50,.mov 59 71,.mov 71 72,.mov 72 59,
  .dec 72,.dec 71,.dec 71,.dec 71,.dec 71,
  .lit 75 0,.mov 76 94,.mov 77 23,.mov 78 27,.mov 80 70,.lit 81 0,.lit 83 0]
def stridePad : List Atom := [
  .inc 70,.inc 70,.inc 70,.inc 70,.inc 70,.inc 70,.inc 70,.inc 70,.inc 70,.inc 70,.inc 70,.inc 70,
  .inc 71,.inc 71,.inc 71,.inc 71,.inc 72,.inc 72,.inc 75,.inc 78]
def skipPad := (PortRecordScale.program ;;ₚ PortRecordScale.lanes) ;;ₚ block introPad ;;ₚ
  loop (.le 30 78) (block stridePad) ;;ₚ block [.mov 82 70]

structure Prefix (x y : Ctrl F P) (g : Zone) (j : Nat) : Prop
    extends Local x y where
  q : y.index 70=g.Q+12*j
  desc : y.index 71=g.desc+4*j
  leaf : y.index 72=g.leaf+2*j
  current : y.index 75=j
  limit : y.index 76=2^g.d
  sender : y.index 77=g.p
  test : y.index 78=x.index 27+j
  base : y.index 80=g.Q
  first : y.index 81=0
  second : y.index 83=0
  save : y.index 96=x.index 50

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem Plan.beginPad (sc : Scalars P) (u : Input F P) (a : Plan x n R p xs ys) :
    ∃ y, Runs sc u ((PortRecordScale.program ;;ₚ PortRecordScale.lanes)) x y (64*width n+7) ∧
      Prefix x (after sc y introPad) (area n R p) 0 := by
  obtain ⟨v,r₁,f⟩ := PortRecordScale.run (sc:=sc) (u:=u) a.rows.dim a.rows.positive
  obtain ⟨c,r₂,h⟩ := PortRecordScale.fill (sc:=sc) (u:=u) f
  have pos : 1≤width n := Nat.pow_pos (by decide)
  have k : c.index 70=(area n R p).Q := by rw [h.keys,a.alloc];rfl
  refine ⟨c,(r₁.seq r₂).mono (by omega),?_,k,?_,?_,rfl,
    h.width,(h.keep 23 (by decide)).trans a.pointer,h.keep 27 (by decide),
    k,rfl,rfl,h.keep 50 (by decide)⟩
  · simp only [introPad,after,act]
    repeat' apply Local.set (ok:=by decide)
    exact h.toLocal
  · change c.index 72-1-1-1-1=floor n R+4*width n+4*(width n-1)
    rw [h.parent,a.alloc];omega
  change c.index 71-1=floor n R+(2^(PortRecordScale.log n+1)-1)
  rw [h.leaf,a.alloc,Nat.pow_succ]
  change floor n R+2*width n-1=floor n R+(width n*2-1)
  omega

omit [DecidableEq F] [DecidableLE P] in
theorem Prefix.stride (sc : Scalars P) (a : Prefix x y g j) :
    Prefix x (after sc y stridePad) g (j+1) := by
  refine ⟨?_,?_,?_,?_,congrArg Nat.succ a.current,a.limit,a.sender,?_,
    a.base,a.first,a.second,a.save⟩
  · simp only [stridePad,after,act]
    repeat' apply Local.set (ok:=by decide)
    exact a.toLocal
  · change y.index 70+12=g.Q+12*(j+1)
    rw [a.q];omega
  · change y.index 71+4=g.desc+4*(j+1)
    rw [a.desc];omega
  · change y.index 72+2=g.leaf+2*(j+1)
    rw [a.leaf];omega
  exact congrArg Nat.succ a.test

theorem skipRun (sc : Scalars P) (u : Input F P) (a : Plan x n R p xs ys)
    (e : x.index 27+(xs.length+ys.length)=x.index 30) :
    ∃ y, Runs sc u skipPad x y (64*width n+22*(xs.length+ys.length)+25) ∧
      Prefix x y (area n R p) (xs.length+ys.length) ∧ y.index 82=y.index 70 := by
  obtain ⟨v,r,b⟩ := a.beginPad sc u
  obtain ⟨w,s,c⟩ := iterate (sc:=sc) (u:=u) (body:=block stridePad) (d:=.le 30 78)
    (n:=xs.length+ys.length) (k:=20) (fun i z => Prefix x z (area n R p) i) b
    (fun i lt f q => ⟨by rw [test,q.keep 30 (by decide),q.test];omega,
      _,straight sc u f stridePad,q.stride sc⟩)
    (fun f q => by rw [test,q.keep 30 (by decide),q.test];omega)
  exact ⟨_,(r.seq ((straight sc u v introPad).seq (s.seq (straight sc u w [.mov 82 70])))).mono
    (by change 64*width n+7+(16+((xs.length+ys.length)*(20+2)+1+1))≤_;omega),
    ⟨c.toLocal.set (k:=82) (by decide) _,c.q,c.desc,c.leaf,c.current,c.limit,
      c.sender,c.test,c.base,c.first,c.second,c.save⟩,rfl⟩

#print axioms Plan.beginPad
#print axioms Prefix.stride
#print axioms skipRun

end PortSeedPair
