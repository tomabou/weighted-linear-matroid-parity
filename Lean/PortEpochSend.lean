import PortEpochArmWord
import PortEpochSeek
/-! One arm vertex, without history storage. Input pointers come from
the real owner→predecessor chain, not a witness-supplied iterator. -/

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

structure Panel (u : Input F P) (a : Desk F P) (x : Ctrl F P) (N T p : Nat) : Prop where
  even : u.m%2=0
  positive : 0<N
  fit : grand u≤N
  space : p+N≤T
  low : 128≤p
  zero : x.index 10=0
  price : x.index 41=p
  pointer : x.index 42=T
  count : x.index 43=grand u
  twice : x.index 44=2*grand u
  dir : Directory T N x a.s
  bound : ∀ i∈a.shelf.axes,i<N
  scores : ∀ i∈a.shelf.axes,x.value (p+2*i+1)=(a.s.g.h i).aux

theorem Panel.copy (h : Panel u a x N T p) (w : Print x y L 11 35)
    (lo : p≤x.index 23) (room : y.index 23≤T) : Panel u a y N T p := by
  have start:=Nat.le_trans h.low lo
  have k:=w.keepLow start
  have size:=h.low
  have top:=h.space
  refine ⟨h.even,h.positive,h.fit,h.space,h.low,(k 10 (by decide) (by decide)).trans h.zero,
    (k 41 (by decide) (by decide)).trans h.price,(k 42 (by decide) (by decide)).trans h.pointer,
    (k 43 (by decide) (by decide)).trans h.count,(k 44 (by decide) (by decide)).trans h.twice,
    h.dir.copy ?_,h.bound,?_⟩
  · intro j l _
    exact w.table _ (by omega) (by omega) (.inr (by omega))
  · intro i m
    exact (w.prices _ (by omega)).trans (h.scores i m)

def marked := priceSeek ;;ₚ readDigits
def regular := fork (.le 44 21) marked (fork (.le 44 24) marked (sendPair 24 21))
def emit := fork (.le 26 10) (push 21) regular

theorem markedRun (sc : Scalars P) (h : Panel u a x N T p)
    (lo : 128≤x.index 23) (sender : x.index 21=i) (gate : x.index 24=a.s.entry i)
    (si : i∈a.shelf.axes) (se : a.s.entry i∈a.shelf.axes) :
    ∃ y, Runs sc u marked x y (46*N+16) ∧ Print x y (labels sc (grand u) (amount a i)) 11 35 ∧
      y.index 26=x.index 26 := by
  obtain ⟨z,r,w,b,g,c⟩:=priceRun (a:=a) sc u sender gate h.count (h.bound _ si) (h.bound _ se)
    (by rw [h.price,h.scores _ si]) (by rw [h.price,h.scores _ se])
  have l:=w.step lo
  obtain ⟨y,t,d⟩:=readRun sc u l ((w.keepLow lo 10 (by decide) (by decide)).trans h.zero)
  rw [g] at t d
  rw [c] at d
  have size:=h.fit
  exact ⟨_,(r.seq t).mono (by omega),w.join (d.weaken (by decide) (by decide)) lo,
    (d.low l 26 (by decide) (by decide) (by decide) (by decide)).trans b⟩

theorem regularRun (v : a.LiveState sc) (h : Panel u a x N T p)
    (lo : 128≤x.index 23) (sender : x.index 21=i) (gate : x.index 24=a.s.entry i)
    (si : a.s.g.role i=.plus) (prev : a.s.prev (a.s.g.block i)=some r) :
    ∃ y, Runs sc u regular x y (46*N+20) ∧ Print x y (visit sc u a i) 11 35 ∧
      y.index 26=x.index 26 := by
  have m := markedRun sc h lo sender gate (v.live si) (v.bound _ (v.book.entrance si prev).1)
  have l : test x (.le 44 21) ↔ 2*grand u≤i:=by
    rw [test,h.twice,sender]
  have r : test x (.le 44 24) ↔ 2*grand u≤a.s.entry i:=by
    rw [test,h.twice,gate]
  simp only [visit,prev,reduceCtorEq,↓reduceIte,Bool.and_eq_true,raw_iff h.even]
  by_cases no : 2*grand u≤i
  · rw [ite_eq_right (by omega)]
    obtain ⟨z,w,d,b⟩:=m
    exact ⟨_,(Runs.yes (l.mpr no) w _).mono (by omega),d,b⟩
  have first : ¬test x (.le 44 21):=fun e=>no (l.mp e)
  by_cases no' : 2*grand u≤a.s.entry i
  · rw [ite_eq_right (by omega)]
    obtain ⟨z,w,d,b⟩:=m
    exact ⟨_,(Runs.no first (Runs.yes (r.mpr no') w _) _).mono (by omega),d,b⟩
  rw [ite_eq_left (by omega)]
  have next : ¬test x (.le 44 24):=fun e=>no' (r.mp e)
  obtain ⟨z,w,d,_⟩:=sendRun sc u 24 21 lo (by decide) (by decide) (by decide)
  rw [sender,gate] at d
  exact ⟨_,(Runs.no first (Runs.no next w _) _).mono (by omega),d.plain,
    d.low lo 26 (by decide) (by decide) (by decide) (by decide)⟩

theorem emitRun (v : a.LiveState sc) (h : Panel u a x N T p)
    (lo : 128≤x.index 23) (sender : x.index 21=i) (gate : x.index 24=a.s.entry i)
    (si : a.s.g.role i=.plus) (prev : x.index 26=pointer T (a.s.prev (a.s.g.block i))) :
    ∃ y, Runs sc u emit x y (46*N+22) ∧ Print x y (visit sc u a i) 11 35 ∧
      y.index 26=x.index 26 := by
  cases eq : a.s.prev (a.s.g.block i) with
  | none =>
    have e : test x (.le 26 10):=by rw [test,prev,eq,pointer,h.zero];omega
    obtain ⟨y,w,d,_⟩:=pushRun sc u 21 lo
    rw [sender] at d
    simp only [visit,eq,↓reduceIte]
    exact ⟨_,(Runs.yes e w _).mono (by omega),d.plain,
      d.low lo 26 (by decide) (by decide) (by decide) (by decide)⟩
  | some j =>
    have b:=h.low;have f:=h.space
    have e : ¬test x (.le 26 10):=by rw [test,prev,eq,pointer,slot,h.zero];omega
    obtain ⟨y,w,d,r⟩:=regularRun v h lo sender gate si eq
    exact ⟨_,(Runs.no e w _).mono (by omega),d,r⟩

#print axioms emitRun

end PortEpoch.Physical.Reader

