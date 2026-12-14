import PortCursor

/-! Detect whether the minimal sending row has one or two live entries on the target pair. -/
namespace PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x y z : Ctrl F P} {i j : Nat}


def Firing (u : Input F P) (x : Ctrl F P) (i j b : Nat) :=
  x.field (loc u i (2*j+b)) ≠ 0

def Flags (u : Input F P) (x y : Ctrl F P) (i j : Nat) : Prop :=
  (y.index 18 = 0 ∧ y.index 19 = 0 ∧ Firing u x i j 0 ∧ ¬Firing u x i j 1) ∨
  (y.index 18 = 1 ∧ y.index 19 = 0 ∧ ¬Firing u x i j 0 ∧ Firing u x i j 1) ∨
  (y.index 18 = 0 ∧ y.index 19 = 1 ∧ Firing u x i j 0 ∧ Firing u x i j 1)

structure CodeResult (u : Input F P) (x y : Ctrl F P) (i j : Nat) : Prop where
  pc : y.pc = 192
  keys : Keys u x y i j
  flags : Flags u x y i j

theorem flags (h : Keys u x y i j) (pc : y.pc=182) (ptr : y.index 15 = loc u i (2*j))
    (found : hit u x i j) :
    ∃ z t, Segment (locate tail sc u) y z t ∧ t ≤ 6 ∧ CodeResult u x z i j := by
  let a := idx y 183 18 0
  let b := jump a 184
  let c := idx b 185 15 (y.index 15+1)
  let d := jump c 186
  let e := jump d 191
  let f := idx e 192 19 1
  let g := jump a 187
  let l := idx g 188 18 1
  let m := idx l 189 15 (y.index 15+1)
  let n := idx m 190 19 0
  let o := jump n 192
  let p := jump c 189
  let q := idx p 190 19 0
  let r := jump q 192
  have h1 : locate tail sc u y = .step a := by
    rw [get tail sc (n:=40) pc]
    change Op.step (idx y (y.pc+1) 18 0) = _
    rw [pc]
  have h2 : locate tail sc u a = .step (if x.field (loc u i (2*j))=0 then g else b) := by
    rw [get tail sc (n:=41) (y:=a) rfl]
    change Op.step (if y.field (y.index 15)=0 then g else b) = _
    rw [h.keep.same.field,ptr]
  have h3 : locate tail sc u b = .step c := by rw [get tail sc (n:=42) (y:=b) rfl]; rfl
  have h4 : locate tail sc u c = .step (if x.field (loc u i (2*j+1))=0 then p else d) := by
    rw [get tail sc (n:=43) (y:=c) rfl]
    change Op.step (if y.field (y.index 15+1)=0 then p else d) = _
    rw [h.keep.same.field,ptr,show loc u i (2*j)+1=loc u i (2*j+1) by unfold loc;omega]
  have h5 : locate tail sc u d = .step e := by rw [get tail sc (n:=44) (y:=d) rfl]; rfl
  have h6 : locate tail sc u e = .step f := by rw [get tail sc (n:=49) (y:=e) rfl]; rfl
  have h7 : locate tail sc u g = .step l := by rw [get tail sc (n:=45) (y:=g) rfl]; rfl
  have h8 : locate tail sc u l = .step m := by rw [get tail sc (n:=46) (y:=l) rfl]; rfl
  have h9 : locate tail sc u m = .step n := by rw [get tail sc (n:=47) (y:=m) rfl]; rfl
  have h10 : locate tail sc u n = .step o := by rw [get tail sc (n:=48) (y:=n) rfl]; rfl
  have h11 : locate tail sc u p = .step q := by rw [get tail sc (n:=47) (y:=p) rfl]; rfl
  have h12 : locate tail sc u q = .step r := by rw [get tail sc (n:=48) (y:=q) rfl]; rfl
  have sa : Keys u x a i j := h.index (by decide)
  by_cases left : x.field (loc u i (2*j))=0
  · rw [ite_eq_left left] at h2
    have right := found.resolve_left (fun e => e left)
    have sl : Keys u x l i j := (sa.moved (p:=187)).index (by decide)
    have sm : Keys u x m i j := sl.index (by decide)
    have sn : Keys u x n i j := sm.index (by decide)
    exact ⟨o,6,.go h1 (.go h2 (.go h7 (.go h8 (.go h9 (.go h10 (.stay _)))))),by decide,
      rfl,sn.moved,.inr (.inl ⟨rfl,rfl,fun f => f left,right⟩)⟩
  · rw [ite_eq_right left] at h2
    have sc' : Keys u x c i j := (sa.moved (p:=184)).index (by decide)
    by_cases right : x.field (loc u i (2*j+1))=0
    · rw [ite_eq_left right] at h4
      have sq : Keys u x q i j := (sc'.moved (p:=189)).index (by decide)
      exact ⟨r,6,.go h1 (.go h2 (.go h3 (.go h4 (.go h11 (.go h12 (.stay _)))))),by decide,
        rfl,sq.moved,.inl ⟨rfl,rfl,left,fun f => f right⟩⟩
    · rw [ite_eq_right right] at h4
      have se : Keys u x e i j := (sc'.moved (p:=186)).moved
      exact ⟨f,6,.go h1 (.go h2 (.go h3 (.go h4 (.go h5 (.go h6 (.stay _)))))),by decide,rfl,se.index (by decide),
        .inr (.inr ⟨rfl,rfl,left,right⟩)⟩

#print axioms flags
end PortEvent
