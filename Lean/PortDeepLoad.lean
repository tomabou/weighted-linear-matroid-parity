import PortDeepDecode
import PortChartGaugeFileReady
namespace PortDeep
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
  {i j k l m n r q d p A B C D E J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}
open PortChart.Exit (Network Ports reverseRole)
open PortChart.Exit.Reopen (H)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (mirror)
open PortGauge.Trim.Yard.Files.Repair (Mirror role)
open PortRefresh.Raw (decode decodeCode changeRaw)
open PortClockShift (changeOne)
open PortGauge.Trim.Yard.Files.Repair (Registry Root readCmd readRun readFee)

def load (t : Table) := (((((readCmd t ;;ₚ atStep 19 36 258) ;;ₚ atStep 20 30 14) ;;ₚ atStep 21 36 280) ;;ₚ atStep 23 30 8) ;;ₚ atStep 28 36 256)

theorem loadRun (sc : Scalars P) (sp : PortFreshBank.Space t u x)
    (ar : Arena t u R x) (dim : x.index 1=physical u.n)
    (reg : Registry x (physical u.n) R V d) (pos : 64≤physical u.n) :
    ∃y,Runs sc u (load t) x y (1260*physical u.n+61) ∧
      Untouched x y 10 48 ∧ Loaded y (physical u.n) (mark u.n R) V := by
  obtain ⟨y0,a,f,g⟩ := readRun sc sp ar dim reg pos
  obtain ⟨y1,p0,e0⟩ := atRun sc u y0 19 36 258 (by decide) (by decide)
  rw [g.dim] at p0
  obtain ⟨y2,p1,e1⟩ := atRun sc u y1 20 30 14 (by decide) (by decide)
  rw [e0.fix 1 (by decide) (by decide),g.dim] at p1
  obtain ⟨y3,p2,e2⟩ := atRun sc u y2 21 36 280 (by decide) (by decide)
  rw [e1.fix 1 (by decide) (by decide),e0.fix 1 (by decide) (by decide),g.dim] at p2
  obtain ⟨y4,p3,e3⟩ := atRun sc u y3 23 30 8 (by decide) (by decide)
  rw [e2.fix 1 (by decide) (by decide),e1.fix 1 (by decide) (by decide),e0.fix 1 (by decide) (by decide),g.dim] at p3
  obtain ⟨y5,p4,e4⟩ := atRun sc u y4 28 36 256 (by decide) (by decide)
  rw [e3.fix 1 (by decide) (by decide),e2.fix 1 (by decide) (by decide),e1.fix 1 (by decide) (by decide),e0.fix 1 (by decide) (by decide),g.dim] at p4
  refine ⟨y5,(((((a.seq p0).seq p1).seq p2).seq p3).seq p4).mono ?_,⟨?_,(e4.field.trans (e3.field.trans (e2.field.trans (e1.field.trans (e0.field.trans f.field))))),(e4.val.trans (e3.val.trans (e2.val.trans (e1.val.trans (e0.val.trans f.val))))),(e4.res.trans (e3.res.trans (e2.res.trans (e1.res.trans (e0.res.trans f.res)))))⟩,?_,?_,?_,?_,?_,?_⟩
  · unfold readFee PortScanMeta.fee;omega
  · intro j m
    rw [e4.fix _ (by omega) (by omega),e3.fix _ (by omega) (by omega),e2.fix _ (by omega) (by omega),e1.fix _ (by omega) (by omega),e0.fix _ (by omega) (by omega),f.same _ m]
  · rw [e4.fix _ (by decide) (by decide),e3.fix _ (by decide) (by decide),e2.fix _ (by decide) (by decide),e1.fix _ (by decide) (by decide),e0.fix _ (by decide) (by decide),g.dim]
  · rw [e4.fix _ (by decide) (by decide),
      e3.fix _ (by decide) (by decide),
      e2.fix _ (by decide) (by decide),
      e1.fix _ (by decide) (by decide),
      e0.sum,
      g.base,
      g.dim]
    unfold mark;omega
  · rw [e4.fix _ (by decide) (by decide),
      e3.fix _ (by decide) (by decide),
      e2.fix _ (by decide) (by decide),
      e1.sum,
      e0.fix 30 (by decide) (by decide),
      e0.fix 1 (by decide) (by decide),
      g.mine,
      g.dim]
    unfold mirror;omega
  · rw [e4.fix _ (by decide) (by decide),
      e3.fix _ (by decide) (by decide),
      e2.sum,
      e1.fix 36 (by decide) (by decide),
      e0.fix 36 (by decide) (by decide),
      e1.fix 1 (by decide) (by decide),
      e0.fix 1 (by decide) (by decide),
      g.base,
      g.dim]
    unfold mark roles;omega
  · rw [e4.fix _ (by decide) (by decide),
      e3.sum,
      e2.fix 30 (by decide) (by decide),
      e1.fix 30 (by decide) (by decide),
      e0.fix 30 (by decide) (by decide),
      e2.fix 1 (by decide) (by decide),
      e1.fix 1 (by decide) (by decide),
      e0.fix 1 (by decide) (by decide),
      g.mine,
      g.dim]
    unfold base;omega
  · rw [e4.sum,
      e3.fix 36 (by decide) (by decide),
      e2.fix 36 (by decide) (by decide),
      e1.fix 36 (by decide) (by decide),
      e0.fix 36 (by decide) (by decide),
      e3.fix 1 (by decide) (by decide),
      e2.fix 1 (by decide) (by decide),
      e1.fix 1 (by decide) (by decide),
      e0.fix 1 (by decide) (by decide),
      g.base,
      g.dim]
    unfold mark;omega

#print axioms loadRun

end PortDeep
