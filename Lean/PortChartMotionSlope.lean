import PortChartMotionSource

/-! Specialization of the generic parity-potential slope to a physical, possibly contracted, normalized station. The outside comparator is an explicit filtered parity basis made only of penalty pairs in the same sheared matrix. -/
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

omit [IntModule P] [LE P] [DecidableLE P] in
theorem alternative (even : u.m%2=0) :
    Basis (normalized u) u.rows (ends ((graph u).filter (fun e=>decide (e∈extra u)))) := by
  have chosen : (graph u).filter (fun e=>decide (e∈extra u))=extra u := by
    have low : u.G.filter (fun e=>decide (e∈extra u))=[] :=
      List.filter_eq_nil_iff.mpr (fun e m=>by simp [ParityPad.disjoint u e m])
    have mid : (extra u).filter (fun e=>decide (e∈extra u))=extra u :=
      List.filter_eq_self.mpr (fun _ m=>_root_.decide_eq_true m)
    have hi : (units u).filter (fun e=>decide (e∈extra u))=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro e member
      have no : e∉extra u := fun ne=>SinglePortStart.apart u even e
        (List.mem_append_right _ ne) member
      simp [no]
    rw [graph,ordinary,List.filter_append,List.filter_append,low,mid,hi,
      List.nil_append,List.append_nil]
  rw [chosen]
  have aligned : Aligned (extra u) :=
    fun e m=>PortPivot.aligned even e
      (List.mem_append_left _ (List.mem_append_right _ m))
  exact (shear_basis (p:=PortPivot.amount u) aligned).mpr (penaltyBasis u even)

omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] in
theorem equalPair {B : List Nat} {e : Nat × Nat} {p p' : Nat→Lex P}
    (zero : single B e=false)
    (eq : col B p' e.1 + col B p' e.2 = col B p e.1+col B p e.2) :
    p' e.1+p' e.2=p e.1+p e.2 := by
  by_cases x : e.1∈B <;> by_cases y : e.2∈B <;>
    simp [single,col,x,y] at zero eq <;> grind

namespace Station
variable (h : Station sc u s w)
include h

theorem slope (f : Free u s.desk s.mark)
    (after : Station sc u (s.shift δ) (w.tick s.desk s.mark δ)) :
    let out := w.tick s.desk s.mark δ
    ParityProgressSlope.Motion (graph u) s.desk.shelf.B w.sets w.cs [] [] w.link
      w.p out.p w.q out.q δ := by
  intro out
  have a := h.armed.ready
  have before := h.escrow
  have later := after.escrow
  refine ⟨?_,before.unique,?_,fun _ m=>by contradiction,?_,fun _ m=>by contradiction,
    fun _ _ _=>by simp,before.due,later.due,fun _ m=>by contradiction,
    fun _ m=>by contradiction,?_,?_⟩
  · rw [List.append_nil];exact before.real
  · rw [List.append_nil];exact before.own
  · intro k m e live one
    exact h.ports.unmarked before.toNetwork (f e live one) m
  · intro e m zero
    exact equalPair zero ((after.valid.charges.real after.valid.shelf m).trans
      (h.valid.charges.real h.valid.shelf m).symm)
  intro e m one v mem
  have role := before.toNetwork.sourceRole a.table a.side h.plain f m one
  have key := f e m one
  have second : s.mark (s.desk.s.g.block e.2)=none := before.whole e m ▸ key
  rcases mem with rfl|rfl
  · simp only [out,Books.tick,velocity,key,role.1,move,List.filter_nil,List.isEmpty_nil,ite_true]
    grind
  simp only [out,Books.tick,velocity,second,role.2.1,move,List.filter_nil,List.isEmpty_nil,ite_true]
  grind

variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem horizon (f : Free u s.desk s.mark) (even : u.m%2=0)
    (deficit : 0<defect s.desk.shelf.B (graph u)) :
    ∃ lim:Lex P,∀ δ:Lex P,0≤δ→
      Station sc u (s.shift δ) (w.tick s.desk s.mark δ)→δ≤lim := by
  have g := h.armed.ready.table
  have h₀ := h.escrow
  have distinct := h₀.layout.order.nodup_iff.mp g.sparse.1
  have rep := g.table
  rw [h₀.layout.1,h₀.layout.2] at rep
  obtain ⟨lim,bound⟩ := ParityProgress.finite (ds:=w.cs) (t:=w.link)
    w.sets [] [] w.p w.q g.part distinct g.real deficit _ (alternative even)
  refine ⟨lim,?_⟩
  intro δ nn z
  apply bound _ _ _ _ _ nn rep (h.slope f z)
  · rw [List.append_nil,List.append_nil];exact z.escrow.ledger.nonneg
  rw [List.append_nil,List.append_nil];exact z.escrow.ledger.dual

#print axioms slope
#print axioms horizon
end Station
end Exit
end PortChart
