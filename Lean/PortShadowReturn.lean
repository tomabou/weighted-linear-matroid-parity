import PortShadowDense
import PortChartGaugeTrimCarry
/-! Recover physical post prices and the durable destination from
metadata, then restore all live signed coordinates in a linear sweep. -/
namespace PortShadow
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Desk Frontline Book)
open PortArm (owner slot Directory)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortChart.Exit (Books velocity)
open PortScanArena (mark Arena)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortScrub (Start atStep atRun roles tags)
open PortClockShift (code)
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
open ParityGuard (Role)
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}
open PortGauge
open PortGauge.Trim (Last Region)
open PortGauge.Reroll (seek seekRun takeWord takeWordRun control controlEq)
open PortChart.Exit (Harvest rack reserve)
open PortChart.Exit.Reopen.Gauge
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable {h : Harvest F P} {p₀ : Region} {routes : Nat→List Nat}
def reentry (t : Table) := ((seek t ;;ₚ takeWord 10 12) ;;ₚ takeWord 5 13) ;;ₚ dense

theorem resumeCopy (sc : Scalars P) (h₀ : Last t u h p₀ x)
    (dim : x.index 1=physical u.n) :
    ∃y,Runs sc u (reentry t) x y (58*physical u.n+22) ∧ Copy x y p₀.D p₀.old (physical u.n) := by
  have low : 49≤control t u.n := by
    have := StencilPivotWindow.ceiling t
    rw [controlEq];omega
  obtain ⟨v,j,e,atZ,_⟩ := seekRun sc t u dim
  obtain ⟨b,k,m,a,src,_⟩ := takeWordRun sc u 12 10 (by decide) atZ low
  obtain ⟨q,l,f,_,dst,kept⟩ := takeWordRun sc u 13 5 (by decide) a (by omega)
  have first : q.index 12=p₀.D :=
    (kept _ (by decide) (by decide)).trans (src.trans
      ((e.same _ (by omega)).trans h₀.ctrl.signed))
  have second : q.index 13=p₀.old := by
    rw [dst,m.same _ (by omega),e.same _ (by omega)]
    exact h₀.old
  have p := PortGauge.Reroll.Same.link (PortGauge.Reroll.Same.link e m) f
  obtain ⟨y,d,c⟩ := denseRun sc u ((p.same 1 (by decide)).trans dim) first second
    (.inr h₀.place.oldPaid)
  exact ⟨y,(((j.seq k).seq l).seq d).mono (by unfold PortGauge.Reroll.seekFee;omega),
    c.prepend ⟨fun i lo=>p.same i (by omega),p.field,p.val,p.res⟩⟩

theorem copyAt (c : Copy x y p₀.D p₀.old (physical u.n)) (h₀ : Last t u h p₀ x)
    (bd : ∀i∈(rack h.board).axes,i<physical u.n) :
    ∀i∈(rack h.board).axes,key y (ptr p₀.old i)=(reserve h.board).p i :=
  fun _ m=>(c.read _ (bd _ m)).trans (h₀.signed _ m)

#print axioms resumeCopy
#print axioms copyAt

end PortShadow
