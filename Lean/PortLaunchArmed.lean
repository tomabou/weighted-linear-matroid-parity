import PortLaunchFrontline
import PortLaunchSample
import ForestFreshAt
namespace PortLaunch
open Lean.Grind ParityCode ParityPrice SinglePortStart ParityBud ParityGrowth
  PortController PortPivot PortEvent PortChart ForestLine.Executable
  PortWeighted ParityGuard ParityDefect
open TensorBlocks (Table)
open ParityPriceRead (Enc)
open ParityPriceDigits (count)
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Field F] [DecidableEq F]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {D : Job F P} {y : Ctrl F P} {t : Table} {price : Cmd} {i j : Nat}

theorem launchArmed (h : Started t price D y) :
    (frontline D.u D.sc t y).Armed D.sc (normalized D.u) D.u.rows
      (ends (ordinary D.u ++ units D.u)) := by
  refine ⟨atLaunch h,?_⟩
  intro i _ e j m
  change j = i ∨ j ∈ [ForestLine.mate i] at m
  rcases m with rfl|m
  · exact e
  rw [List.mem_singleton] at m
  change (load D.u D.sc y).g.role i = .idle at e
  change (load D.u D.sc y).g.role j = .idle
  rw [m]
  simp only [load,launchFrame,(ForestLine.partner i).1] at e ⊢
  exact e

theorem Sorted.armed (h : Sorted t D y) :
    (frontline D.u D.sc t y).Armed D.sc (normalized D.u) D.u.rows
      (ends (ordinary D.u ++ units D.u)) := by
  have v := launchArmed h.start
  exact v

theorem Sorted.noClock (h : Sorted t D y) :
    let s := frontline D.u D.sc t y
    s.run.last.Armed D.sc (normalized D.u) D.u.rows (ends (ordinary D.u ++ units D.u)) ∧
    Frontline.Verified s s.run D.sc (normalized D.u) D.u.rows
      (ends (ordinary D.u ++ units D.u)) ∧
    s.run.scans ≤ 2*span D.u+2 ∧ s.run.last.width ≤ 5*span D.u+2 ∧
      s.run.queries ≤ (2*span D.u+2)*(5*span D.u+2) := by
  have v := PortLaunch.noClock h.start
  exact ⟨h.armed.last,v⟩

theorem Sorted.shifted (h : Sorted t D y)
    (closed : Closed (desk D.u D.sc t y).s.g (desk D.u D.sc t y).shelf.M)
    {δ : Lex P} (tick : h.sample.timed D.sc = some δ) :
    let s := frontline D.u D.sc t y
    0 < δ ∧ (s.shift δ).Armed D.sc (normalized D.u) D.u.rows
      (ends (ordinary D.u ++ units D.u)) ∧
    ¬Closed (s.shift δ).desk.s.g (s.shift δ).desk.shelf.M := by
  obtain ⟨_,pos,w,q⟩ := h.armed.ordered (cap:=none) closed h.sample.rows h.sample.cols
    (fun _ e => nomatch e) tick
  exact ⟨pos,w,q.resolve_left (by simp)⟩

#print axioms launchArmed
#print axioms Sorted.armed
#print axioms Sorted.noClock
#print axioms Sorted.shifted
end PortLaunch
