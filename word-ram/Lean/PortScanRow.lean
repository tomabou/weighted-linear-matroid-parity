import PortScanCell

/-! Retire the known inactive suffix of each physical row, then iterate over all rows. -/
namespace PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x y z : Ctrl F P} {i j : Nat}


structure Skip (u : Input F P) (x y : Ctrl F P) (i j : Nat) : Prop where
  track : Track u x y i 132
  field : y.index 17 = loc u i (2*count u+2*j)
  num : y.index 13 = j
  opt : Least u x i (count u) (best y)

theorem leavePairs (start : Begin sc u x) (h : Scan u x y i (count u) 110 (count u)) :
    ∃ z, Segment (execute tail sc u) y z 2 ∧ Skip u x z i 0 := by
  let a := jump y 131
  let b := idx a 132 13 0
  have lim : y.index 4 = count u := (h.axis.track.same.idx _ (by decide)).trans start.mem.frame.count
  have h1 : execute tail sc u y = .step a := by
    rw [fetch tail sc (n:=23) h.axis.track.pc]
    change Op.step (if y.index 4 ≤ y.index 13 then jump y 131 else jump y (y.pc+1)) = _
    rw [lim,h.axis.num,ite_eq_left (Nat.le_refl _)]
  have h2 : execute tail sc u a = .step b := by rw [fetch tail sc (n:=44) (y:=a) rfl]; rfl
  exact ⟨b,.go h1 (.go h2 (.stay _)),⟨rfl,(h.axis.track.same.moved (pc:=131)).index (by decide),
    h.axis.track.row,h.axis.track.main,h.axis.track.aux⟩,h.axis.field,rfl,h.opt⟩

theorem skipStep (start : Begin sc u x) (h : Skip u x y i j) (hj : j < u.m) :
    ∃ z, Segment (execute tail sc u) y z 5 ∧ Skip u x z i (j+1) := by
  let a := jump y 133
  let b := idx a 134 17 (y.index 17+1)
  let c := idx b 135 17 (y.index 17+2)
  let d := idx c 136 13 (y.index 13+1)
  let e := jump d 132
  have lim : y.index 0 = u.m := (h.track.same.idx _ (by decide)).trans start.mem.frame.height
  have h1 : execute tail sc u y = .step a := by
    rw [fetch tail sc (n:=45) h.track.pc]
    change Op.step (if y.index 0 ≤ y.index 13 then jump y 137 else jump y (y.pc+1)) = _
    rw [lim,h.num,ite_eq_right (Nat.not_le.mpr hj),h.track.pc]
  have h2 : execute tail sc u a = .step b := by rw [fetch tail sc (n:=46) (y:=a) rfl]; rfl
  have h3 : execute tail sc u b = .step c := by rw [fetch tail sc (n:=47) (y:=b) rfl]; rfl
  have h4 : execute tail sc u c = .step d := by rw [fetch tail sc (n:=48) (y:=c) rfl]; rfl
  have h5 : execute tail sc u d = .step e := by rw [fetch tail sc (n:=49) (y:=d) rfl]; rfl
  have sb : Same x b := (h.track.same.moved (pc:=133)).index (by decide)
  have sc' : Same x c := sb.index (by decide)
  have sd : Same x d := sc'.index (by decide)
  refine ⟨e,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.stay _))))),⟨rfl,sd.moved,h.track.row,
    h.track.main,h.track.aux⟩,?_,congrArg (fun n => n+1) h.num,h.opt⟩
  change y.index 17 + 2 = _
  rw [h.field]; unfold loc; omega

theorem skipAll (start : Begin sc u x) (h : Skip u x y i j) (n : Nat) (lim : j+n = u.m) :
    ∃ z, Segment (execute tail sc u) y z (5*n) ∧ Skip u x z i u.m := by
  induction n generalizing y j with
  | zero =>
    have hj : j=u.m := by omega
    subst j
    exact ⟨_,.stay _,h⟩
  | succ n ih =>
    obtain ⟨a,p,ha⟩ := skipStep tail sc start h (by omega)
    obtain ⟨z,q,hz⟩ := ih ha (by omega)
    rw [Nat.mul_succ]
    exact ⟨_,join p q,hz⟩

theorem bumpRow (start : Begin sc u x) (h : Skip u x y i u.m) (even : u.m%2=0) :
    ∃ z, Segment (execute tail sc u) y z 6 ∧ ScanRow u x z (i+1) := by
  let a := jump y 137
  let b := idx a 138 11 (y.index 11+1)
  let c := idx b 139 12 (y.index 12+1)
  let d := idx c 140 12 (y.index 12+2)
  let e := idx d 141 15 (y.index 12+3)
  let f := jump e 106
  have lim : y.index 0 = u.m := (h.track.same.idx _ (by decide)).trans start.mem.frame.height
  have h1 : execute tail sc u y = .step a := by
    rw [fetch tail sc (n:=45) h.track.pc]
    change Op.step (if y.index 0 ≤ y.index 13 then jump y 137 else jump y (y.pc+1)) = _
    rw [lim,h.num,ite_eq_left (Nat.le_refl _)]
  have h2 : execute tail sc u a = .step b := by rw [fetch tail sc (n:=50) (y:=a) rfl]; rfl
  have h3 : execute tail sc u b = .step c := by rw [fetch tail sc (n:=51) (y:=b) rfl]; rfl
  have h4 : execute tail sc u c = .step d := by rw [fetch tail sc (n:=52) (y:=c) rfl]; rfl
  have h5 : execute tail sc u d = .step e := by rw [fetch tail sc (n:=53) (y:=d) rfl]; rfl
  have h6 : execute tail sc u e = .step f := by rw [fetch tail sc (n:=54) (y:=e) rfl]; rfl
  have sb : Same x b := (h.track.same.moved (pc:=137)).index (by decide)
  have sc' : Same x c := sb.index (by decide)
  have sd : Same x d := sc'.index (by decide)
  have se : Same x e := sd.index (by decide)
  refine ⟨f,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.go h6 (.stay _)))))),⟨rfl,se.moved,congrArg (fun n => n+1) h.track.row,
    ?_,?_⟩,?_,h.opt.nextRow⟩
  · change y.index 12 + 2 = slot (count u + (i+1))
    rw [h.track.main]; unfold slot; omega
  · change y.index 12 + 3 = slot (count u + (i+1))+1
    rw [h.track.main]; unfold slot; omega
  · change y.index 17 = loc u (i+1) 0
    rw [h.field,bounds even]
    unfold loc
    rw [Nat.succ_mul i (span u),Nat.add_zero]
    unfold span; omega

variable [Std.IsLinearOrder P]

def spanTime (u : Input F P) := 18*count u + 5*u.m + 12

theorem scanOneRow (start : Begin sc u x) (even : u.m%2=0) (h : ScanRow u x y i)
    (hi : i < u.m) :
    ∃ z t, Segment (execute tail sc u) y z t ∧ t ≤ spanTime u ∧ ScanRow u x z (i+1) := by
  obtain ⟨a,p,ha⟩ := enterRow tail sc start h hi
  obtain ⟨b,t,q,ht,hb⟩ := scanPairs tail sc start ha hi (count u) (Nat.zero_add _)
  obtain ⟨c,r,hc⟩ := leavePairs tail sc start hb
  obtain ⟨d,s,hd⟩ := skipAll tail sc start hc u.m (Nat.zero_add _)
  obtain ⟨e,v,he⟩ := bumpRow tail sc start hd even
  exact ⟨_,_,join p (join q (join r (join s v))),by unfold spanTime;omega,he⟩

theorem scanRows (start : Begin sc u x) (even : u.m%2=0) (h : ScanRow u x y i)
    (n : Nat) (lim : i+n = u.m) :
    ∃ z t, Segment (execute tail sc u) y z t ∧ t ≤ n*spanTime u ∧ ScanRow u x z u.m := by
  induction n generalizing y i with
  | zero =>
    have hi : i=u.m := by omega
    subst i
    exact ⟨_,0,.stay _,Nat.zero_le _,h⟩
  | succ n ih =>
    obtain ⟨a,t,p,ht,ha⟩ := scanOneRow tail sc start even h (by omega)
    obtain ⟨z,r,q,hr,hz⟩ := ih ha (by omega)
    rw [Nat.succ_mul]
    exact ⟨_,_,join p q,by omega,hz⟩

#print axioms bumpRow
#print axioms scanRows
end PortEvent
