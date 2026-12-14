import PortSignedCapLoad

namespace PortSignedCap
open Lean.Grind ParityPrice ParityCode ParityMachine
open PortChart hiding key choose
open PortChart.Exit (Books)
open ForestLine.Executable (Desk)
open PortDeadlineMerge (key cell)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6500000
set_option maxRecDepth 6500

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] {sc : Scalars P} {u : Input F P}
  {x y : Ctrl F P} {w : Books P} {a : Desk F P} {mark : Nat→Option Nat}
  {n R : Nat} {slot : Nat→Nat} {ks : List Nat}

def capWalk : List Atom := [.inc 86,.inc 86,.inc 86,.inc 86,.inc 87]
def capTurn : Cmd := loadCard ;;ₚ block capWalk
def capDeck : Cmd := PortChart.loop (.le 88 86) capTurn

def rawDeck (x : Ctrl F P) (a : Nat) : Nat→List Nat
  | 0=>[]
  | k+1=>x.index a::rawDeck x (a+1) k

structure Deck (w : Books P) (a : Desk F P) (mark : Nat→Option Nat)
    (n R : Nat) (slot : Nat→Nat) (ks : List Nat) (x : Ctrl F P) : Prop where
  p : 100≤x.index 86
  d : 100≤x.index 87
  finish : x.index 88=x.index 86+4*ks.length
  raw : ∀ i (h : i<ks.length),
    Card x w a mark n R (x.index 86+4*i) (slot ks[i]) ks[i]
  apart : ∀ i, i<ks.length→
    ∀ j,x.index 87≤j→j<x.index 87+ks.length →
      j<x.index 86+4*i ∨ x.index 86+4*i+3<j
  marks : ∀ i,i<ks.length→
    ∀ j,x.index 87≤j→j<x.index 87+ks.length→j≠x.index (x.index 86+4*i+1)
  roles : ∀ i∈a.shelf.axes,∀ j,x.index 87≤j→j<x.index 87+ks.length→j≠roleAt n R i
  words : PortRole.Words n R x a

structure DeckOut (x y : Ctrl F P) (n : Nat) : Prop where
  p : y.index 86=x.index 86+4*n
  d : y.index 87=x.index 87+n
  finish : y.index 88=x.index 88
  anchors : ∀ j,83≤j→j≤85→y.index j=x.index j
  keep : ∀ j,j<75 ∨ 87<j → (j<x.index 87 ∨ x.index 87+n≤j) → y.index j=x.index j
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem walkFrame (x : Ctrl F P) (j : Nat) (h : j≠86) (k : j≠87) :
    (after sc x capWalk).index j=x.index j := by simp [capWalk,after,act,setI,put,h,k]

theorem deckOne (d : Deck w a mark n R slot (k::ks) x) (net : PortChart.Exit.Network u a mark w) :
    ∃ y,Runs sc u capTurn x y 27 ∧ DeckOut x y 1 ∧
      y.index (x.index 87)=(if w.falling a mark k then slot k else 0) ∧
      Deck w a mark n R slot ks y := by
  have h : Card x w a mark n R (x.index 86) (slot k) k := by
    exact d.raw 0 (by simp)
  obtain ⟨z,run,res,keep,mf,vf,rr⟩ := h.ready (sc:=sc) (u:=u) rfl rfl d.d d.words net
  let y := after sc z capWalk
  have base : z.index 86=x.index 86 := keep 86 (.inr (by decide)) (by have := d.d;omega)
  have dest : z.index 87=x.index 87 := keep 87 (.inr (by decide)) (by have := d.d;omega)
  have F : y.index 86=x.index 86+4 := by simp [y,capWalk,after,act,setI,put,base]
  have D : y.index 87=x.index 87+1 := by simp [y,capWalk,after,act,setI,put,dest]
  have E : y.index 88=x.index 88 := (walkFrame z _ (by decide) (by decide)).trans
    (keep 88 (.inr (by decide)) (by have := d.d;omega))
  have stable (j : Nat) (hj : j<75 ∨ 87<j) (apart : j≠x.index 87) : y.index j=x.index j :=
    (walkFrame z _ (by omega) (by omega)).trans (keep _ (hj.imp_right (by omega)) apart)
  have exactCell : y.index (x.index 87)=(if w.falling a mark k then slot k else 0) := by
    rw [show y.index (x.index 87)=_ from walkFrame z _ (by have := d.d;omega) (by have := d.d;omega)]
    exact res
  refine ⟨y,run.seq (straight sc u z capWalk),⟨F,D,E,?_,fun _ hj a=>stable _ hj (by omega),
    mf,vf,rr⟩,exactCell,?_⟩
  · intro j jl jr
    exact (walkFrame z _ (by omega) (by omega)).trans (keep _ (.inr (by omega)) (by have := d.d;omega))
  · refine ⟨by have := d.p;omega,by have := d.d;omega,?_,?_,?_,?_,?_,?_⟩
    · simp only [E,F,d.finish,List.length_cons]
      omega
    · intro i il
      have il' : i+1<(k::ks).length := by simp;omega
      have I : y.index 86+4*i = x.index 86+4*(i+1) := by omega
      let p := x.index 86+4*(i+1)
      have old : Card x w a mark n R p (slot ks[i]) ks[i] := d.raw (i+1) il'
      have bound (l : Nat) (ll : l≤3) : y.index (p+l)=x.index (p+l) := by
        have lo := old.low
        have b := d.apart _ il' _ (Nat.le_refl _) (by simp)
        change _ < p ∨ p+3 < _ at b
        exact stable _ (.inr (by omega)) (by omega)
      have m : y.index (x.index (p+1))=x.index (x.index (p+1)) :=
        stable _ (.inr (by have := old.markCell;omega))
          (Ne.symm (d.marks _ il' _ (Nat.le_refl _) (by simp)))
      rw [I]
      change Card y w a mark n R p (slot ks[i]) ks[i]
      refine ⟨old.low,old.gap,?_,?_,?_,?_,?_⟩
      · rw [←Nat.add_zero p,bound 0 (by decide),Nat.add_zero,old.price]
      · rw [bound 1 (by decide)]
        exact old.markCell
      · rw [bound 1 (by decide),m,old.marked]
      · rw [bound 2 (by decide),old.left]
      · rw [bound 3 (by decide),old.right]
    · intro i hi j jl jr
      rw [F] at *
      have h := d.apart (i+1) (by simp;omega) j (by omega) (by simp;omega)
      omega
    · intro i hi j jl jr
      have idx : y.index 86+4*i=x.index 86+4*(i+1) := by omega
      have il : i+1<(k::ks).length := by simp;omega
      rw [idx]
      have old := d.raw _ il
      have b := d.apart _ il _ (Nat.le_refl _) (by simp)
      rw [stable _ (.inr (by have := old.low;omega)) (by omega)]
      exact d.marks _ il _ (by omega) (by simp;omega)
    · intro i im j jl jr
      exact d.roles i im j (by omega) (by simp;omega)
    · intro i im
      have g := (d.raw 0 (by simp)).gap
      have m := d.roles i im (x.index 87) (Nat.le_refl _) (by simp)
      have K : 87<roleAt n R i := by unfold roleAt;omega
      change y.index (roleAt n R i)=_
      rw [stable _ (.inr K) m.symm]
      exact d.words i im

#print axioms deckOne

theorem deckRun (d : Deck w a mark n R slot ks x) (net : PortChart.Exit.Network u a mark w) :
    ∃ y,Runs sc u capDeck x y (29*ks.length+1) ∧ DeckOut x y ks.length ∧
      rawDeck y (x.index 87) ks.length=ks.map (fun k=>if w.falling a mark k then slot k else 0) := by
  induction ks generalizing x with
  | nil =>
    have test' : test x (.le 88 86) := by
      change x.index 88≤x.index 86
      simpa using Nat.le_of_eq d.finish
    exact ⟨x,Runs.stop sc u test' _,⟨by simp,by simp,rfl,fun _ _ _=>rfl,
      fun _ _ _=>rfl,rfl,rfl,rfl⟩,rfl⟩
  | cons k ks ih =>
    have cont : ¬test x (.le 88 86) := by
      change ¬x.index 88≤x.index 86
      rw [d.finish,List.length_cons]
      omega
    obtain ⟨m,go,mov,value,mv⟩ := deckOne (sc:=sc) d net
    obtain ⟨y,tr,st,res⟩ := ih mv
    have run := Runs.again cont go tr
    refine ⟨y,run.mono (by simp only [List.length_cons];omega),?_,?_⟩
    · refine ⟨by rw [st.p,mov.p];simp;omega,by rw [st.d,mov.d];simp;omega,
        st.finish.trans mov.finish,fun j l h=>(st.anchors j l h).trans (mov.anchors j l h),?_,
        st.val.trans mov.val,st.field.trans mov.field,st.res.trans mov.res⟩
      intro j g side
      exact (st.keep j g (by rw [mov.d];simp only [List.length_cons] at side;omega)).trans
        (mov.keep j g (by simp only [List.length_cons] at side;omega))
    have hi : 87 < x.index 87 := by have := d.d;omega
    have old : y.index (x.index 87)=m.index (x.index 87) :=
      st.keep _ (.inr hi) (.inl (by rw [mov.d];omega))
    rw [List.length_cons,rawDeck,old,value,←mov.d,res,List.map_cons]

#print axioms deckRun
end PortSignedCap
