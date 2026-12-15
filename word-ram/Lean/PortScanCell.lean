import PortScanCompare

/-! One ordinary pair: evaluate exactly the field mask, compare if needed, advance the index banks. -/
namespace PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x y z : Ctrl F P} {i j : Nat}


theorem enterRow (start : Begin sc u x) (h : ScanRow u x y i) (hi : i < u.m) :
    ∃ z, Segment (execute tail sc u) y z 4 ∧ Scan u x z i 0 110 0 := by
  let a := jump y 107
  let b := idx a 108 14 16
  let c := idx b 109 16 17
  let d := idx c 110 13 0
  have lim : y.index 0 = u.m := (h.track.same.idx _ (by decide)).trans start.mem.frame.height
  have h1 : execute tail sc u y = .step a := by
    rw [fetch tail sc (n:=19) h.track.pc]
    change Op.step (if y.index 0 ≤ y.index 11 then jump y 142 else jump y (y.pc+1)) = _
    rw [lim,h.track.row,ite_eq_right (Nat.not_le.mpr hi),h.track.pc]
  have h2 : execute tail sc u a = .step b := by rw [fetch tail sc (n:=20) (y:=a) rfl]; rfl
  have h3 : execute tail sc u b = .step c := by rw [fetch tail sc (n:=21) (y:=b) rfl]; rfl
  have h4 : execute tail sc u c = .step d := by rw [fetch tail sc (n:=22) (y:=c) rfl]; rfl
  have sb : Same x b := (h.track.same.moved (pc:=107)).index (by decide)
  have sc' : Same x c := sb.index (by decide)
  exact ⟨d,.go h1 (.go h2 (.go h3 (.go h4 (.stay _)))),⟨⟨rfl,sc'.index (by decide),h.track.row,
    h.track.main,h.track.aux⟩,h.field,rfl,rfl,rfl⟩,h.opt⟩

theorem testHit (start : Begin sc u x) (h : Scan u x y i j 110 j) (hj : j < count u) :
    ∃ z t, Segment (execute tail sc u) y z t ∧ t ≤ 4 ∧
      ((Scan u x z i j 115 j ∧ hit u x i j) ∨ (Scan u x z i j 124 j ∧ ¬ hit u x i j)) := by
  let a := jump y 111
  let b := jump y 113
  let c := idx b 114 18 (y.index 17+1)
  have lim : y.index 4 = count u := (h.axis.track.same.idx _ (by decide)).trans start.mem.frame.count
  have h1 : execute tail sc u y = .step a := by
    rw [fetch tail sc (n:=23) h.axis.track.pc]
    change Op.step (if y.index 4 ≤ y.index 13 then jump y 131 else jump y (y.pc+1)) = _
    rw [lim,h.axis.num,ite_eq_right (Nat.not_le.mpr hj),h.axis.track.pc]
  have h2 : execute tail sc u a = .step
      (if x.field (loc u i (2*j)) = 0 then b else jump y 112) := by
    rw [fetch tail sc (n:=24) (y:=a) rfl]
    change Op.step (if y.field (y.index 17) = 0 then b else jump y 112) = _
    rw [h.axis.track.same.field,h.axis.field]
  have h3 : execute tail sc u (jump y 112) = .step (jump y 115) := by
    rw [fetch tail sc (n:=25) (y:=jump y 112) rfl]; rfl
  have h4 : execute tail sc u b = .step c := by
    rw [fetch tail sc (n:=26) (y:=b) rfl]; rfl
  have h5 : execute tail sc u c = .step
      (if x.field (loc u i (2*j+1)) = 0 then jump c 124 else jump c 115) := by
    rw [fetch tail sc (n:=27) (y:=c) rfl]
    change Op.step (if y.field (y.index 17+1) = 0 then jump c 124 else jump c 115) = _
    rw [h.axis.track.same.field,h.axis.field,show loc u i (2*j)+1=loc u i (2*j+1) by unfold loc;omega]
  have ac (p : Nat) : Axis u x (jump c p) i j p := by
    have sc' : Same x c := (h.axis.track.same.moved (pc:=113)).index (by decide)
    exact ⟨⟨rfl,sc'.moved,h.axis.track.row,h.axis.track.main,h.axis.track.aux⟩,h.axis.field,
      h.axis.num,h.axis.main,h.axis.aux⟩
  by_cases l : x.field (loc u i (2*j)) = 0
  · rw [ite_eq_left l] at h2
    by_cases r : x.field (loc u i (2*j+1)) = 0
    · rw [ite_eq_left r] at h5
      exact ⟨_,4,.go h1 (.go h2 (.go h4 (.go h5 (.stay _)))),by decide,
        .inr ⟨⟨ac _,h.opt⟩,by simp [hit,l,r]⟩⟩
    · rw [ite_eq_right r] at h5
      exact ⟨_,4,.go h1 (.go h2 (.go h4 (.go h5 (.stay _)))),by decide,
        .inl ⟨⟨ac _,h.opt⟩,.inr r⟩⟩
  · rw [ite_eq_right l] at h2
    have s : Same y (jump y 115) := (Same.refl y).moved
    exact ⟨_,3,.go h1 (.go h2 (.go h3 (.stay _))),by decide,
      .inl ⟨⟨h.axis.follow s rfl rfl,h.opt⟩,.inl l⟩⟩

theorem advance (h : Scan u x y i j 124 (j+1)) :
    ∃ z, Segment (execute tail sc u) y z 7 ∧ Scan u x z i (j+1) 110 (j+1) := by
  let a := idx y 125 17 (y.index 17+1)
  let b := idx a 126 17 (y.index 17+2)
  let c := idx b 127 14 (y.index 14+1)
  let d := idx c 128 14 (y.index 14+2)
  let e := idx d 129 16 (y.index 14+3)
  let f := idx e 130 13 (y.index 13+1)
  let g := jump f 110
  have h1 : execute tail sc u y = .step a := by
    rw [fetch tail sc (n:=37) h.axis.track.pc]
    change Op.step (idx y (y.pc+1) 17 (y.index 17+1)) = _
    rw [h.axis.track.pc]
  have h2 : execute tail sc u a = .step b := by rw [fetch tail sc (n:=38) (y:=a) rfl]; rfl
  have h3 : execute tail sc u b = .step c := by rw [fetch tail sc (n:=39) (y:=b) rfl]; rfl
  have h4 : execute tail sc u c = .step d := by rw [fetch tail sc (n:=40) (y:=c) rfl]; rfl
  have h5 : execute tail sc u d = .step e := by rw [fetch tail sc (n:=41) (y:=d) rfl]; rfl
  have h6 : execute tail sc u e = .step f := by rw [fetch tail sc (n:=42) (y:=e) rfl]; rfl
  have h7 : execute tail sc u f = .step g := by rw [fetch tail sc (n:=43) (y:=f) rfl]; rfl
  have sa : Same x a := h.axis.track.same.index (by decide)
  have sb : Same x b := sa.index (by decide)
  have sc' : Same x c := sb.index (by decide)
  have sd : Same x d := sc'.index (by decide)
  have se : Same x e := sd.index (by decide)
  have sf : Same x f := se.index (by decide)
  refine ⟨g,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.go h6 (.go h7 (.stay _))))))),⟨⟨rfl,sf.moved,h.axis.track.row,h.axis.track.main,
    h.axis.track.aux⟩,?_,?_,?_,?_⟩,h.opt⟩
  · change y.index 17 + 2 = loc u i (2*(j+1))
    rw [h.axis.field]; unfold loc; omega
  · exact congrArg (fun n => n+1) h.axis.num
  · change y.index 14 + 2 = slot (j+1)
    rw [h.axis.main]; unfold slot; omega
  · change y.index 14 + 3 = slot (j+1)+1
    rw [h.axis.main]; unfold slot; omega

variable [Std.IsLinearOrder P]
theorem scanStep (start : Begin sc u x) (h : Scan u x y i j 110 j)
    (hi : i < u.m) (hj : j < count u) :
    ∃ z t, Segment (execute tail sc u) y z t ∧ t ≤ 18 ∧ Scan u x z i (j+1) 110 (j+1) := by
  obtain ⟨a,t,p,ht,⟨ha,f⟩|⟨ha,f⟩⟩ := testHit tail sc start h hj
  · obtain ⟨b,r,q,hr,hb⟩ := improve tail sc start ha ⟨hi,hj,f⟩
    obtain ⟨z,v,hz⟩ := advance tail sc hb
    exact ⟨_,_,join p (join q v),by omega,hz⟩
  · have hn : Scan u x a i j 124 (j+1) :=
      ⟨ha.axis,ha.opt.step hi hj (.inr ⟨rfl,fun w => False.elim (f w)⟩)⟩
    obtain ⟨z,v,hz⟩ := advance tail sc hn
    exact ⟨_,_,join p v,by omega,hz⟩

theorem scanPairs (start : Begin sc u x) (h : Scan u x y i j 110 j)
    (hi : i < u.m) (n : Nat) (lim : j+n = count u) :
    ∃ z t, Segment (execute tail sc u) y z t ∧ t ≤ 18*n ∧ Scan u x z i (count u) 110 (count u) := by
  induction n generalizing y j with
  | zero =>
    have hj : j = count u := by omega
    subst j
    exact ⟨_,0,.stay _,Nat.zero_le _,h⟩
  | succ n ih =>
    obtain ⟨a,t,p,ht,ha⟩ := scanStep tail sc start h hi (by omega)
    obtain ⟨z,r,q,hr,hz⟩ := ih ha (by omega)
    exact ⟨_,_,join p q,by omega,hz⟩

#print axioms testHit
#print axioms scanPairs
end PortEvent
