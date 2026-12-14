import PortStripsSection
namespace PortStrips
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortRoster (Roster)
open PortScanArena (Arena Protected mark)
open PortLaunch.Records (ptr)
open PortRole (bank Words)
open PortClockShift (code)
open ParityGuard (Role)
open PeelArray (Block)
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {u : Input F P}
  {R n i j k p q l m : Nat} {xs ys : List Nat} {r : Roster} {a : Desk F P}
open PortOrder (Emit spare pick pickRun)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {φ : Role} {ρ : Nat → Role}

open PortOrder (Pass Track)
open PortZero (lanes Queue)


def side (row : Bool) := if row then 2 else 0
def rail (row : Bool) (φ : Role) := sectionCmd (side row) φ ;;ₚ sectionCmd (side row+1) φ
def fill (row : Bool) (φ : Role) (i : Nat) := rail row φ ;;ₚ block [.mov (i+1) 73]

theorem Window.together (sc : Scalars P) (φ : Role) (h : Window t u R a x)
    (sl₁ : Strip t u R k xs x) (sl₂ : ∀{y},Board t u R a y → Strip t u R (k+1) ys y)
    (small : k+1<4) (mem : xs++ys⊆a.shelf.axes) (size : xs.length+ys.length≤physical u.n)
    (fit : x.index 73+physical u.n≤bank u.n R) :
    ∃ y,Runs sc u (sectionCmd k φ ;;ₚ sectionCmd (k+1) φ) x y (13*physical u.n+26) ∧
      Emit x y (selected a.s.g.role φ (queueBase t u) (xs++ys)) := by
  obtain ⟨b,g,f⟩ := h.readRun sc φ sl₁ (by omega)
    (fun _ c=>mem (List.mem_append_left _ c)) (by omega)
  have le := limited a.s.g.role φ (queueBase t u) xs
  have next : b.index 73+ys.length≤bank u.n R := by rw [f.stop];omega
  have r := h.emit f (by omega)
  obtain ⟨y,j,t'⟩ := r.readRun sc φ (sl₂ r.active) small
    (fun _ c=>mem (List.mem_append_right _ c)) next
  exact ⟨y,(g.seq j).mono (by omega),by
    rw [selected,List.filter_append,List.map_append];exact f.join t'⟩

theorem Window.railRun (sc : Scalars P) (row : Bool) (φ : Role) (h : Window t u R a x)
    (fit : x.index 73+physical u.n≤bank u.n R) :
    ∃ y,Runs sc u (rail row φ) x y (13*physical u.n+26) ∧
      Emit x y (lanes a (queueBase t u) row φ) := by
  have size := h.bound
  change ((a.shelf.B++a.shelf.D)++(a.shelf.N++a.shelf.E)).length≤physical u.n at size
  simp only [List.length_append] at size
  cases row
  · exact h.together sc φ h.active.B (fun b=>b.D) (by decide)
      (fun _ m=>List.mem_append_left _ m) (by omega) fit
  exact h.together sc φ h.active.N (fun b=>b.E) (by decide)
    (fun _ m=>List.mem_append_right _ m) (by omega) fit

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
theorem Window.fillRun (sc : Scalars P) (row : Bool) (φ : Role) (h : Window t u R a x)
    (fit : x.index 73+physical u.n≤bank u.n R) (reg : 49≤i ∧ i≤52) :
    ∃ y,Runs sc u (fill row φ i) x y (13*physical u.n+27) ∧
      Pass x y i (lanes a (queueBase t u) row φ) := by
  obtain ⟨v,b,p⟩ := h.railRun sc row φ fit
  exact ⟨_,b.seq (straight sc u v [.mov (i+1) 73]),PortOrder.mark p reg⟩

#print axioms Window.fillRun
end PortStrips
