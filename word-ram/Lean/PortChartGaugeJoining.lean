import PortChartGaugeClock

/-! At contraction birth the child stems do not change their signed prices. The new tip's absolute height is exactly the catalogue parent price. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

namespace Stack
open ForestLine.Executable (Frontline)
open Sweeper (Pass Clear)
variable {xs : List Nat}

def birth (a : Desk F P) (c : Cutout) := a.shelf.axes.filter (fun i=>decide (a.s.keep c i))

def extend (a : Desk F P) (w : Books P) (c : Cutout) (routes : Heritage.MapBook) :
    Heritage.MapBook := fun k=>if k=Desk.spare w.cs then birth a c else routes k

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem retained (m : k∈w.cs) : extend a w c routes k=routes k :=
  ite_eq_right (Nat.ne_of_lt (Desk.spareGt m))

omit [DecidableEq F] [DecidableLE P] in
theorem bornLabel (v : a.LiveState sc) (i : Nat) : i∈birth a c ↔ a.s.keep c i := by
  rw [birth,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h=>h.2,fun h=>⟨v.bound _ h.1,h⟩⟩

omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] in
theorem folderHeight (a : Desk F P) (w : Books P) (c : Cutout) (t b i : Nat) :
    H (w.folder a c t b) i=height w.sets w.cs (posted w a c t b) w.q i := by
  have free : Desk.spare w.cs∉w.cs := fun m=>Nat.lt_irrefl _ (Desk.spareGt m)
  unfold Books.folder
  dsimp only
  cases a.s.before c with
  | none => rfl
  | some r => exact (newMetrics (S:=w.sets) (p:=posted w a c t b) (q:=w.q)
      free (area a c t) i i).2

omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] in
theorem oldHeight (w : Books P) (fr : a.shelf.Fresh (a.tag c t b)) (atOld : i∈a.shelf.axes) :
    H (w.folder a c t b) i=H w i := by
  rw [folderHeight,posted,ParityProgressWitness.height,oldPrice fr atOld]
  rfl

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable (base : OpenPhase sc u s w)
    (fork : Fork base.base.armed.ready.live.family x y c)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) (stem : s.desk.s.before c=some r)
include base fork fr

omit [DecidableEq P] in
theorem newDocket (cab : Cabinet s w) : Docket (w.folder s.desk c t b) := by
  have e := base.base.escrow
  have v := base.base.armed.ready.live
  have fresh := e.folder fr base.base.armed.ready.table v rfl rfl fork
  exact ⟨cab.top.respond e.loc fr .fuse,fresh.unique,fresh.own,fresh.due⟩

include stem

theorem newAnchor :
    start (w.folder s.desk c t b) (Desk.spare w.cs) = s.desk.s.input (s.desk.s.before c) := by
  let a := s.desk
  have v := base.base.armed.ready.live
  obtain ⟨sender,_,parent⟩ := fork.root
  have pr : a.s.prev (a.s.g.block c.neck)=some r := parent.trans stem
  have gate := (v.book.parent _ _ sender pr).2.2.2
  have bud₀ := (bornData (w:=w) fr stem).2
  have free : b∉a.shelf.axes := fr.2.1
  have zero : depth w.sets w.q w.cs b=0 := by
    have price := vacantPrice (q:=w.q) (p:=w.p) base.base.escrow.loc.scope free
    rw [ParityProgressWitness.height] at price
    grind
  have atB : posted w a c t b b=a.s.g.h (a.tag c t b).gate := by
    rw [posted,install,ite_eq_right (show b≠(a.tag c t b).tip from fr.2.2.symm),ite_eq_left (show b=(a.tag c t b).bud from rfl)]
  have flat : ancestorPay (w.folder a c t b) (Desk.spare w.cs)=0 := by
    unfold ancestorPay
    rw [bud₀]
    let out := w.folder a c t b
    have h := folderHeight a w c t b b
    have eq : out.p b=posted w a c t b b := by
      dsimp only [out,Books.folder]
      rw [show a.s.before c=some r from stem]
      rfl
    change out.p b-depth out.sets out.q out.cs b=posted w a c t b b-depth w.sets w.q w.cs b at h
    change depth out.sets out.q out.cs b=0
    rw [eq,zero] at h
    grind
  rw [start,bud₀,flat,folderHeight,ParityProgressWitness.height,zero]
  rw [show posted w s.desk c t b b=s.desk.s.g.h (s.desk.tag c t b).gate from atB,stem,Book.input]
  change -(a.s.g.h (a.s.gate (a.s.g.block c.neck))-0)-(0+0)=a.s.g.h r
  grind

#print axioms newDocket
#print axioms newAnchor
end Stack
end Gauge
end Reopen
end Exit
end PortChart

