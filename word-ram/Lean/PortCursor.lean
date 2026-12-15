import PortStride

/-! A bounded row scan to reach the requested ordinary pair and read its two field entries. -/
namespace PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x y z : Ctrl F P} {i j : Nat}


variable {r : Nat}
def seekRowTime (u : Input F P) := 5*u.g + 6*u.m + 7

theorem nextInput (h : Address u x y i j r) (lt : r < i) :
    ∃ z, Segment (locate tail sc u) y z 2 ∧ Stride u x z i j 162 (loc u r 0) 2 0 ∧
      z.index 16 = count u+r := by
  let a := jump y 161
  let b := idx a 162 17 0
  have h1 : locate tail sc u y = .step a := by
    rw [get tail sc (n:=18) h.pc]
    change Op.step (if y.index 11 ≤ y.index 16 then jump y 176 else jump y (y.pc+1)) = _
    rw [h.keys.row,h.row,ite_eq_right (by omega),h.pc]
  have h2 : locate tail sc u a = .step b := by rw [get tail sc (n:=19) (y:=a) rfl]; rfl
  exact ⟨_,.go h1 (.go h2 (.stay _)),⟨(h.keys.moved (p:=161)).index (by decide),rfl,h.cur,rfl⟩,h.row⟩

theorem nextPad (h : Stride u x y i j 167 (loc u r 0) 2 u.g) :
    ∃ z, Segment (locate tail sc u) y z 1 ∧ Stride u x z i j 168 (loc u r 0+2*u.g) 3 0 ∧
      z.index 16 = y.index 16 := by
  let a := idx y 168 17 0
  have v : locate tail sc u y = .step a := by
    rw [get tail sc (n:=25) h.pc]
    change Op.step (idx y (y.pc+1) 17 0) = _
    rw [h.pc]
  exact ⟨_,.go v (.stay _),⟨h.keys.index (by decide),rfl,h.cur,rfl⟩,rfl⟩

theorem nextRow (h : Stride u x y i j 174 (loc u r 0+2*u.g) 3 u.m) (row : y.index 16=count u+r) :
    ∃ z, Segment (locate tail sc u) y z 2 ∧ Address u x z i j (r+1) := by
  let a := idx y 175 16 (y.index 16+1)
  let b := jump a 160
  have h1 : locate tail sc u y = .step a := by
    rw [get tail sc (n:=32) h.pc]
    change Op.step (idx y (y.pc+1) 16 (y.index 16+1)) = _
    rw [h.pc]
  have h2 : locate tail sc u a = .step b := by rw [get tail sc (n:=33) (y:=a) rfl]; rfl
  have sa : Keys u x a i j := h.keys.index (by decide)
  refine ⟨_,.go h1 (.go h2 (.stay _)),sa.moved,rfl,?_,?_⟩
  · change y.index 16+1 = count u+(r+1)
    rw [row,Nat.add_assoc]
  · change y.index 15 = loc u (r+1) 0
    rw [h.cur];unfold loc;rw [Nat.succ_mul r (span u)]
    unfold span Input.n; omega

theorem skipOne (start : Ready sc u x) (h : Address u x y i j r) (lt : r < i) :
    ∃ z, Segment (locate tail sc u) y z (seekRowTime u) ∧ Address u x z i j (r+1) := by
  obtain ⟨a,p,ha,ea⟩ := nextInput tail sc h lt
  obtain ⟨b,q,hb,eb⟩ := byInputAll tail sc start ha _ (Nat.zero_add _)
  obtain ⟨c,v,hc,ec⟩ := nextPad tail sc hb
  obtain ⟨d,w,hd,ed⟩ := byPadAll tail sc start hc _ (Nat.zero_add _)
  obtain ⟨e,t,he⟩ := nextRow tail sc hd (ed.trans (ec.trans (eb.trans ea)))
  rw [show seekRowTime u = 2+(6*u.m+1)+1+(5*u.g+1)+2 by unfold seekRowTime; omega]
  exact ⟨_,join p (join q (join v (join w t))),he⟩

theorem skipRows (start : Ready sc u x) (h : Address u x y i j r) (n : Nat) (len : r+n=i) :
    ∃ z, Segment (locate tail sc u) y z (n*seekRowTime u) ∧ Address u x z i j i := by
  induction n generalizing y r with
  | zero =>
    have : r=i := by omega
    subst r
    rw [Nat.zero_mul]
    exact ⟨_,.stay _,h⟩
  | succ n ih =>
    obtain ⟨a,p,ha⟩ := skipOne tail sc start h (by omega)
    obtain ⟨z,q,hz⟩ := ih ha (by omega)
    rw [Nat.succ_mul]
    exact ⟨_,join p q,hz⟩

theorem enterOrdinary (h : Address u x y i j i) :
    ∃ z, Segment (locate tail sc u) y z 2 ∧ Stride u x z i j 177 (loc u i 0) 2 0 := by
  let a := jump y 176
  let b := idx a 177 17 0
  have h1 : locate tail sc u y = .step a := by
    rw [get tail sc (n:=18) h.pc]
    change Op.step (if y.index 11 ≤ y.index 16 then jump y 176 else jump y (y.pc+1)) = _
    rw [h.keys.row,h.row,ite_eq_left (Nat.le_refl _)]
  have h2 : locate tail sc u a = .step b := by rw [get tail sc (n:=34) (y:=a) rfl]; rfl
  exact ⟨_,.go h1 (.go h2 (.stay _)),(h.keys.moved (p:=176)).index (by decide),rfl,h.cur,rfl⟩

theorem readCursor (start : Ready sc u x) (h : Keys u x y i j) (pc : y.pc=158) :
    ∃ z, Segment (locate tail sc u) y z (i*seekRowTime u+5*j+5) ∧
      Keys u x z i j ∧ z.pc=182 ∧ z.index 15 = loc u i (2*j) := by
  obtain ⟨a,p,ha⟩ := beginCursor tail sc start h pc
  obtain ⟨b,q,hb⟩ := skipRows tail sc start ha _ (Nat.zero_add _)
  obtain ⟨c,t,hc⟩ := enterOrdinary tail sc hb
  obtain ⟨d,s,hd,_⟩ := byLineAll tail sc hc _ (Nat.zero_add _)
  rw [show i*seekRowTime u+5*j+5 = 5*j+1+2+i*seekRowTime u+2 by omega]
  exact ⟨_,join p (join q (join t s)),hd.keys,hd.pc,by rw [hd.cur];unfold loc;omega⟩

#print axioms readCursor
end PortEvent
