import PortLocateKeys

/-! Field address calculation explicitly charges every single increment of the index machine. -/
namespace PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x y z : Ctrl F P} {i j : Nat}


variable {k a d r p : Nat}

structure Stride (u : Input F P) (x y : Ctrl F P) (i j p a d k : Nat) : Prop where
  keys : Keys u x y i j
  pc : y.pc = p
  cur : y.index 15 = a + d*k
  num : y.index 17 = k

structure Address (u : Input F P) (x y : Ctrl F P) (i j r : Nat) : Prop where
  keys : Keys u x y i j
  pc : y.pc = 160
  row : y.index 16 = count u+r
  cur : y.index 15 = loc u r 0

theorem beginCursor (start : Ready sc u x) (h : Keys u x y i j) (pc : y.pc=158) :
    ∃ z, Segment (locate tail sc u) y z 2 ∧ Address u x z i j 0 := by
  let a := idx y 159 15 0
  let b := idx a 160 16 (y.index 4)
  have h1 : locate tail sc u y = .step a := by
    rw [get tail sc (n:=16) pc]
    change Op.step (idx y (y.pc+1) 15 0) = _
    rw [pc]
  have h2 : locate tail sc u a = .step b := by rw [get tail sc (n:=17) (y:=a) rfl]; rfl
  have sa : Keys u x a i j := h.index (by decide)
  refine ⟨_,.go h1 (.go h2 (.stay _)),sa.index (by decide),rfl,?_,?_⟩
  · exact (h.keep.same.idx _ (by decide)).trans start.beginState.mem.frame.count
  · change 0 = loc u 0 0
    simp [loc]

theorem byInputStep (start : Ready sc u x) (h : Stride u x y i j 162 a 2 k) (lt : k < u.g) :
    ∃ z, Segment (locate tail sc u) y z 5 ∧ Stride u x z i j 162 a 2 (k+1) ∧
      z.index 16 = y.index 16 := by
  let b := jump y 163
  let c := idx b 164 15 (y.index 15+1)
  let d := idx c 165 15 (y.index 15+2)
  let e := idx d 166 17 (y.index 17+1)
  let f := jump e 162
  have lim : y.index 1 = u.g := (h.keys.keep.same.idx _ (by decide)).trans start.beginState.mem.frame.width
  have h1 : locate tail sc u y = .step b := by
    rw [get tail sc (n:=20) h.pc]
    change Op.step (if y.index 1 ≤ y.index 17 then jump y 167 else jump y (y.pc+1)) = _
    rw [lim,h.num,ite_eq_right (Nat.not_le.mpr lt),h.pc]
  have h2 : locate tail sc u b = .step c := by rw [get tail sc (n:=21) (y:=b) rfl]; rfl
  have h3 : locate tail sc u c = .step d := by rw [get tail sc (n:=22) (y:=c) rfl]; rfl
  have h4 : locate tail sc u d = .step e := by rw [get tail sc (n:=23) (y:=d) rfl]; rfl
  have h5 : locate tail sc u e = .step f := by rw [get tail sc (n:=24) (y:=e) rfl]; rfl
  have sb : Keys u x b i j := h.keys.moved
  have sc : Keys u x c i j := sb.index (by decide)
  have sd : Keys u x d i j := sc.index (by decide)
  have se : Keys u x e i j := sd.index (by decide)
  refine ⟨_,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.stay _))))),⟨se.moved,rfl,?_,congrArg (fun n=>n+1) h.num⟩,rfl⟩
  change y.index 15+2 = a+2*(k+1)
  rw [h.cur]; omega

theorem byInputAll (start : Ready sc u x) (h : Stride u x y i j 162 a 2 k)
    (n : Nat) (len : k+n=u.g) :
    ∃ z, Segment (locate tail sc u) y z (5*n+1) ∧ Stride u x z i j 167 a 2 u.g ∧
      z.index 16 = y.index 16 := by
  induction n generalizing y k with
  | zero =>
    have : k=u.g := by omega
    subst k
    have lim : y.index 1 = u.g := (h.keys.keep.same.idx _ (by decide)).trans start.beginState.mem.frame.width
    have v : locate tail sc u y = .step (jump y 167) := by
      rw [get tail sc (n:=20) h.pc]
      change Op.step (if y.index 1 ≤ y.index 17 then jump y 167 else jump y (y.pc+1)) = _
      rw [lim,h.num,ite_eq_left (Nat.le_refl _)]
    exact ⟨_,.go v (.stay _),⟨h.keys.moved,rfl,h.cur,h.num⟩,rfl⟩
  | succ n ih =>
    obtain ⟨w,v,hw,e⟩ := byInputStep tail sc start h (by omega)
    obtain ⟨z,q,hz,e'⟩ := ih hw (by omega)
    rw [show 5*(n+1)+1 = 5*n+1+5 by omega]
    exact ⟨_,join v q,hz,e'.trans e⟩

theorem byPadStep (start : Ready sc u x) (h : Stride u x y i j 168 a 3 k) (lt : k < u.m) :
    ∃ z, Segment (locate tail sc u) y z 6 ∧ Stride u x z i j 168 a 3 (k+1) ∧
      z.index 16 = y.index 16 := by
  let b := jump y 169
  let c := idx b 170 15 (y.index 15+1)
  let d := idx c 171 15 (y.index 15+2)
  let e := idx d 172 15 (y.index 15+3)
  let f := idx e 173 17 (y.index 17+1)
  let g := jump f 168
  have lim : y.index 0 = u.m := (h.keys.keep.same.idx _ (by decide)).trans start.beginState.mem.frame.height
  have h1 : locate tail sc u y = .step b := by
    rw [get tail sc (n:=26) h.pc]
    change Op.step (if y.index 0 ≤ y.index 17 then jump y 174 else jump y (y.pc+1)) = _
    rw [lim,h.num,ite_eq_right (Nat.not_le.mpr lt),h.pc]
  have h2 : locate tail sc u b = .step c := by rw [get tail sc (n:=27) (y:=b) rfl]; rfl
  have h3 : locate tail sc u c = .step d := by rw [get tail sc (n:=28) (y:=c) rfl]; rfl
  have h4 : locate tail sc u d = .step e := by rw [get tail sc (n:=29) (y:=d) rfl]; rfl
  have h5 : locate tail sc u e = .step f := by rw [get tail sc (n:=30) (y:=e) rfl]; rfl
  have h6 : locate tail sc u f = .step g := by rw [get tail sc (n:=31) (y:=f) rfl]; rfl
  have sb : Keys u x b i j := h.keys.moved
  have sc : Keys u x c i j := sb.index (by decide)
  have sd : Keys u x d i j := sc.index (by decide)
  have se : Keys u x e i j := sd.index (by decide)
  have sf : Keys u x f i j := se.index (by decide)
  refine ⟨_,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.go h6 (.stay _)))))),⟨sf.moved,rfl,?_,congrArg (fun n=>n+1) h.num⟩,rfl⟩
  change y.index 15+3 = a+3*(k+1)
  rw [h.cur]; omega

theorem byPadAll (start : Ready sc u x) (h : Stride u x y i j 168 a 3 k)
    (n : Nat) (len : k+n=u.m) :
    ∃ z, Segment (locate tail sc u) y z (6*n+1) ∧ Stride u x z i j 174 a 3 u.m ∧
      z.index 16 = y.index 16 := by
  induction n generalizing y k with
  | zero =>
    have : k=u.m := by omega
    subst k
    have lim : y.index 0 = u.m := (h.keys.keep.same.idx _ (by decide)).trans start.beginState.mem.frame.height
    have v : locate tail sc u y = .step (jump y 174) := by
      rw [get tail sc (n:=26) h.pc]
      change Op.step (if y.index 0 ≤ y.index 17 then jump y 174 else jump y (y.pc+1)) = _
      rw [lim,h.num,ite_eq_left (Nat.le_refl _)]
    exact ⟨_,.go v (.stay _),⟨h.keys.moved,rfl,h.cur,h.num⟩,rfl⟩
  | succ n ih =>
    obtain ⟨w,v,hw,e⟩ := byPadStep tail sc start h (by omega)
    obtain ⟨z,q,hz,e'⟩ := ih hw (by omega)
    rw [show 6*(n+1)+1 = 6*n+1+6 by omega]
    exact ⟨_,join v q,hz,e'.trans e⟩

theorem byLineStep (h : Stride u x y i j 177 a 2 k) (lt : k < j) :
    ∃ z, Segment (locate tail sc u) y z 5 ∧ Stride u x z i j 177 a 2 (k+1) ∧
      z.index 16 = y.index 16 := by
  let b := jump y 178
  let c := idx b 179 15 (y.index 15+1)
  let d := idx c 180 15 (y.index 15+2)
  let e := idx d 181 17 (y.index 17+1)
  let f := jump e 177
  have lim : y.index 13 = j := h.keys.col
  have h1 : locate tail sc u y = .step b := by
    rw [get tail sc (n:=35) h.pc]
    change Op.step (if y.index 13 ≤ y.index 17 then jump y 182 else jump y (y.pc+1)) = _
    rw [lim,h.num,ite_eq_right (Nat.not_le.mpr lt),h.pc]
  have h2 : locate tail sc u b = .step c := by rw [get tail sc (n:=36) (y:=b) rfl]; rfl
  have h3 : locate tail sc u c = .step d := by rw [get tail sc (n:=37) (y:=c) rfl]; rfl
  have h4 : locate tail sc u d = .step e := by rw [get tail sc (n:=38) (y:=d) rfl]; rfl
  have h5 : locate tail sc u e = .step f := by rw [get tail sc (n:=39) (y:=e) rfl]; rfl
  have sb : Keys u x b i j := h.keys.moved
  have sc : Keys u x c i j := sb.index (by decide)
  have sd : Keys u x d i j := sc.index (by decide)
  have se : Keys u x e i j := sd.index (by decide)
  refine ⟨_,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.stay _))))),⟨se.moved,rfl,?_,congrArg (fun n=>n+1) h.num⟩,rfl⟩
  change y.index 15+2 = a+2*(k+1)
  rw [h.cur]; omega

theorem byLineAll (h : Stride u x y i j 177 a 2 k)
    (n : Nat) (len : k+n=j) :
    ∃ z, Segment (locate tail sc u) y z (5*n+1) ∧ Stride u x z i j 182 a 2 j ∧
      z.index 16 = y.index 16 := by
  induction n generalizing y k with
  | zero =>
    have : k=j := by omega
    subst k
    have lim : y.index 13 = j := h.keys.col
    have v : locate tail sc u y = .step (jump y 182) := by
      rw [get tail sc (n:=35) h.pc]
      change Op.step (if y.index 13 ≤ y.index 17 then jump y 182 else jump y (y.pc+1)) = _
      rw [lim,h.num,ite_eq_left (Nat.le_refl _)]
    exact ⟨_,.go v (.stay _),⟨h.keys.moved,rfl,h.cur,h.num⟩,rfl⟩
  | succ n ih =>
    obtain ⟨w,v,hw,e⟩ := byLineStep tail sc h (by omega)
    obtain ⟨z,q,hz,e'⟩ := ih hw (by omega)
    rw [show 5*(n+1)+1 = 5*n+1+5 by omega]
    exact ⟨_,join v q,hz,e'.trans e⟩

#print axioms byInputAll
#print axioms byPadAll
#print axioms byLineAll
end PortEvent
