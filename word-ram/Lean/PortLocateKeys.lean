import PortLocateCode

/-! Recovery of the first tight line with just one pass over the ordered tags. -/
namespace PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x y z : Ctrl F P} {i j : Nat}


variable {k : Nat}

theorem startRoot (h : Ready sc u x) :
    ∃ y, Segment (locate tail sc u) x y 2 ∧ FindRoot x y 0 := by
  let a := idx x 143 11 0
  let b := idx a 144 12 17
  have h1 : locate tail sc u x = .step a := by
    rw [get tail sc (n:=0) h.pc]
    change Op.step (idx x (x.pc+1) 11 0) = _
    rw [h.pc]
  have h2 : locate tail sc u a = .step b := by rw [get tail sc (n:=1) (y:=a) rfl]; rfl
  have sa : Keep x a := (Keep.refl x).index (by decide)
  exact ⟨_,.go h1 (.go h2 (.stay _)),rfl,sa.index (by decide),rfl,rfl⟩

def probe (y : Ctrl F P) := val y 145 11 (y.value (y.index 12) + y.value 10)

theorem inspect (start : Ready sc u x) (h : FindRoot x y k) :
    locate tail sc u y = .step (probe y) ∧
    locate tail sc u (probe y) = .step
      (if digit x k + x.value 10 ≤ 0 then jump (probe y) 147 else jump (probe y) 146) ∧
    (probe y).value 11 = digit x k + x.value 10 := by
  have z : y.value 2 = 0 := (h.keep.same.val _ (by decide)).trans start.beginState.mem.frame.zeroW
  have eq : y.value (y.index 12) + y.value 10 = digit x k + x.value 10 := by
    rw [h.tag,h.keep.aux]; exact congrArg (fun v => v+x.value 10) (h.keep.word k)
  refine ⟨?_,?_,eq⟩
  · rw [get tail sc (n:=2) h.pc]
    change Op.step (val y (y.pc+1) 11 (y.value (y.index 12) + y.value 10)) = _
    rw [h.pc]; rfl
  · rw [get tail sc (n:=3) (y:=probe y) rfl]
    change Op.step (if y.value (y.index 12) + y.value 10 ≤ y.value 2 then jump (probe y) 147
      else jump (probe y) 146) = _
    rw [eq,z]

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem rootStep (start : Ready sc u x) (h : FindRoot x y k)
    (w : AtBest u x i j) (lt : k < count u+i) :
    ∃ z, Segment (locate tail sc u) y z 6 ∧ FindRoot x z (k+1) := by
  let a := jump (probe y) 147
  let b := idx a 148 12 (y.index 12+1)
  let c := idx b 149 12 (y.index 12+2)
  let d := idx c 150 11 (y.index 11+1)
  let e := jump d 144
  obtain ⟨h1,h2,_⟩ := inspect tail sc start h
  have p : Written sc u x (grand u) := start.beginState.prices
  rw [ite_eq_left (negative p w lt)] at h2
  have h3 : locate tail sc u a = .step b := by rw [get tail sc (n:=5) (y:=a) rfl]; rfl
  have h4 : locate tail sc u b = .step c := by rw [get tail sc (n:=6) (y:=b) rfl]; rfl
  have h5 : locate tail sc u c = .step d := by rw [get tail sc (n:=7) (y:=c) rfl]; rfl
  have h6 : locate tail sc u d = .step e := by rw [get tail sc (n:=8) (y:=d) rfl]; rfl
  have sa : Keep x a := (h.keep.value (p:=145)
    (v:=y.value (y.index 12)+y.value 10)).moved
  have sb : Keep x b := sa.index (by decide)
  have sc' : Keep x c := sb.index (by decide)
  have sd : Keep x d := sc'.index (by decide)
  refine ⟨_,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.go h6 (.stay _)))))),rfl,sd.moved,congrArg (fun n => n+1) h.key,?_⟩
  change y.index 12+2 = slot (k+1)+1
  rw [h.tag]; unfold slot; omega

theorem allRoots (start : Ready sc u x) (h : FindRoot x y k)
    (w : AtBest u x i j) (n : Nat) (len : k+n=count u+i) :
    ∃ z, Segment (locate tail sc u) y z (6*n) ∧ FindRoot x z (count u+i) := by
  induction n generalizing y k with
  | zero =>
    have : k = count u+i := by omega
    subst k
    exact ⟨_,.stay _,h⟩
  | succ n ih =>
    obtain ⟨a,p,ha⟩ := rootStep tail sc start h w (by omega)
    obtain ⟨z,q,hz⟩ := ih ha (by omega)
    rw [Nat.mul_succ]
    exact ⟨_,join p q,hz⟩

theorem startPair (start : Ready sc u x) (h : FindRoot x y (count u+i)) (w : AtBest u x i j) :
    ∃ z, Segment (locate tail sc u) y z 5 ∧ FindPair u x z i j 0 := by
  let a := jump (probe y) 146
  let b := jump a 151
  let c := idx b 152 13 0
  let d := idx c 153 14 17
  obtain ⟨h1,h2,eq⟩ := inspect tail sc start h
  have p : Written sc u x (grand u) := start.beginState.prices
  obtain ⟨e,pos⟩ := present p w
  have pos' : ¬ digit x j ≤ 0 := by grind
  rw [e,ite_eq_right pos'] at h2
  have h3 : locate tail sc u a = .step b := by rw [get tail sc (n:=4) (y:=a) rfl]; rfl
  have h4 : locate tail sc u b = .step c := by rw [get tail sc (n:=9) (y:=b) rfl]; rfl
  have h5 : locate tail sc u c = .step d := by rw [get tail sc (n:=10) (y:=c) rfl]; rfl
  have sa : Keep x a := (h.keep.value (p:=145)
    (v:=y.value (y.index 12)+y.value 10)).moved
  have sc' : Keep x c := (sa.moved (p:=151)).index (by decide)
  exact ⟨_,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.stay _))))),rfl,sc'.index (by decide),h.key,h.tag,eq.trans e,rfl,rfl⟩

theorem pairStep (start : Ready sc u x) (h : FindPair u x y i j k) (w : AtBest u x i j)
    (lt : k < j) : ∃ z, Segment (locate tail sc u) y z 5 ∧ FindPair u x z i j (k+1) := by
  let a := jump y 154
  let b := idx a 155 14 (y.index 14+1)
  let c := idx b 156 14 (y.index 14+2)
  let d := idx c 157 13 (y.index 13+1)
  let e := jump d 153
  have p : Written sc u x (grand u) := start.beginState.prices
  have lt' := lessDigit p (show j < grand u by have := w.2.1;unfold grand;omega) lt
  have hit : ¬ y.value 11 ≤ y.value (y.index 14) := by
    rw [h.target,h.ptr,show y.value (slot k+1) = digit x k from h.keep.word _]
    grind
  have h1 : locate tail sc u y = .step a := by
    rw [get tail sc (n:=11) h.pc]
    change Op.step (if y.value 11 ≤ y.value (y.index 14) then jump y 158 else jump y (y.pc+1)) = _
    rw [ite_eq_right hit,h.pc]
  have h2 : locate tail sc u a = .step b := by rw [get tail sc (n:=12) (y:=a) rfl]; rfl
  have h3 : locate tail sc u b = .step c := by rw [get tail sc (n:=13) (y:=b) rfl]; rfl
  have h4 : locate tail sc u c = .step d := by rw [get tail sc (n:=14) (y:=c) rfl]; rfl
  have h5 : locate tail sc u d = .step e := by rw [get tail sc (n:=15) (y:=d) rfl]; rfl
  have sb : Keep x b := (h.keep.moved (p:=154)).index (by decide)
  have sc' : Keep x c := sb.index (by decide)
  have sd : Keep x d := sc'.index (by decide)
  refine ⟨_,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.stay _))))),rfl,sd.moved,h.key,h.tag,h.target,congrArg (fun n=>n+1) h.pos,?_⟩
  change y.index 14+2 = slot (k+1)+1
  rw [h.ptr]; unfold slot; omega

theorem allPairs (start : Ready sc u x) (h : FindPair u x y i j k)
    (w : AtBest u x i j) (n : Nat) (len : k+n=j) :
    ∃ z, Segment (locate tail sc u) y z (5*n) ∧ FindPair u x z i j j := by
  induction n generalizing y k with
  | zero =>
    have : k=j := by omega
    subst k
    exact ⟨_,.stay _,h⟩
  | succ n ih =>
    obtain ⟨a,p,ha⟩ := pairStep tail sc start h w (by omega)
    obtain ⟨z,q,hz⟩ := ih ha (by omega)
    rw [Nat.mul_succ]
    exact ⟨_,join p q,hz⟩

theorem keyScan (start : Ready sc u x) (w : AtBest u x i j) :
    ∃ z, Segment (locate tail sc u) x z (6*(count u+i)+5*j+8) ∧ Keys u x z i j ∧ z.pc=158 := by
  obtain ⟨a,p,ha⟩ := startRoot tail sc start
  obtain ⟨b,q,hb⟩ := allRoots tail sc start ha w _ (Nat.zero_add _)
  obtain ⟨c,r,hc⟩ := startPair tail sc start hb w
  obtain ⟨d,s,hd⟩ := allPairs tail sc start hc w _ (Nat.zero_add _)
  have v : locate tail sc u d = .step (jump d 158) := by
    rw [get tail sc (n:=11) hd.pc]
    change Op.step (if d.value 11 ≤ d.value (d.index 14) then jump d 158 else jump d (d.pc+1)) = _
    rw [hd.target,hd.ptr,show d.value (slot j+1) = digit x j from hd.keep.word _,ite_eq_left (Std.le_refl _)]
  have z : Segment (locate tail sc u) d (jump d 158) 1 := .go v (.stay _)
  rw [show 6*(count u+i)+5*j+8=1+5*j+5+6*(count u+i)+2 by omega]
  exact ⟨_,join p (join q (join r (join s z))),⟨hd.keep.moved,hd.key,hd.pos⟩,rfl⟩

#print axioms keyScan
end PortEvent
