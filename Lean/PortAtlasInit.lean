import PortAtlasSeal
import PortLaneColdFloor
/-! Initial pair-planting contract for an ordinary chart, with the
same three register witnesses and allocator geometry as the cold launch. -/
namespace PortAtlas
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortRecordStart (Banks output roles)
open PortFreshBank (Space)
open PortScanArena (Arena Protected)
open StencilRelink (Buffer)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open StencilPort (header)
open PortLaunch.Records (base)
open ForestLine.Executable (Desk)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd}
open PortCold (Sealed)
open PortScanArena (dynamic)
structure Prepared (prior : Request t price D x) (y : Ctrl F P) (trees : Trees) :
    Prop extends Padded prior y trees where
  markers : Sealed y
  floor : y.index 60=dynamic D.u.n (x.index 2)

abbrev Init (L : Nat) (prior : Request t price D x) (y : Ctrl F P) (trees : Trees) :=
  Prepared prior y trees ∧ y.index 87=PortScanArena.limit D.u.n (x.index 2)-D.N ∧
  y.index 60+L*(8*PortScanSort.levels D.N+4*PortScanSort.levels D.N)+
    (D.N*D.N)*(4*PortScanSort.levels D.N)+4*PortScanSort.levels D.N≤y.index 87 ∧
  y.index 87+2*PortScanSort.levels D.N≤PortScanArena.limit D.u.n (x.index 2)

open PortLaneColdFloor (fetchRun trimRun program)
variable {prior : Request t price D x}
theorem initialise (cold : Prepared prior z trees) (wide : 128≤header t)
    {L : Nat} (lbound : L≤2*D.N) :
    ∃ y, Runs D.sc D.u (program t) z y (PortScanMeta.fee D.N+4*D.N+40) ∧
      Prepared prior y trees ∧
      y.index 87=PortScanArena.limit D.u.n (x.index 2)-D.N ∧
      y.index 60+L*(8*PortScanSort.levels D.N+4*PortScanSort.levels D.N)+
        (D.N*D.N)*(4*PortScanSort.levels D.N)+4*PortScanSort.levels D.N≤y.index 87 ∧
      y.index 87+2*PortScanSort.levels D.N≤PortScanArena.limit D.u.n (x.index 2) ∧
      (∀ i, i≠86 → i≠87 → y.index i=z.index i) ∧ y.value=z.value ∧ y.field=z.field ∧ y.result=z.result := by
  have dim : z.index 1=D.N := cold.chart.buffer.live.factors.dim
  have posN : D.N=physical D.u.n := rfl
  obtain ⟨a,found,above,keep,av,af,ar⟩ := fetchRun (sc:=D.sc)
    wide cold.chart.space cold.arena (fun i lo hi => cold.markers i (by omega) (by omega))
  have alloc := PortLaneScratchBound.capacityRoom (R:=x.index 2) (L:=L) (Q:=D.N*D.N) D.positive
    (by simpa only [posN] using lbound) (by rw [←posN]; exact Nat.le_refl _)
  have enough : D.N≤PortScanArena.limit D.u.n (x.index 2) := by
    dsimp only at alloc
    rw [←posN] at alloc
    omega
  obtain ⟨y,trimmed,stack,fr,yv,yf,yr⟩ :=
    trimRun (sc:=D.sc) (u:=D.u) (x:=a) ((keep 1 (by decide)).trans dim) above enough
  have fixed (i : Nat) (hi : i≠86) (lo : i≠87) : y.index i=z.index i :=
    (fr i hi lo).trans (keep i lo)
  have pad : Padded prior y trees := cold.toPadded.paddedNext wide
    (fun i h => fixed i (by omega) (by omega)) (fixed 70 (by decide) (by decide))
    (fixed 80 (by decide) (by decide)) (fixed 82 (by decide) (by decide))
    (yv.trans av) (yf.trans af) (yr.trans ar)
  have base : y.index 60=PortScanArena.dynamic D.u.n (x.index 2) :=
    (fixed 60 (by decide) (by decide)).trans cold.floor
  refine ⟨y,?_,⟨pad,(fun i hl hu => (fixed i (by omega) (by omega)).trans (cold.markers i hl hu)),base⟩,
    stack,?_,?_,fixed,yv.trans av,yf.trans af,yr.trans ar⟩
  · unfold program
    exact ((found.seq trimmed)).mono (by rw [posN];omega)
  · rw [base,stack]
    simpa [PortScanArena.dynamic,←posN] using alloc.1
  · rw [stack]
    simpa [←posN] using alloc.2

#print axioms initialise
end PortAtlas

