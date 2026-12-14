import PortChartReleaseApplied
import PortClipState
import BoardChronicleSurge

/-! Account for all three edits: one Schur rank edit and two
detachments. The reset field is the actual count, not a worst case. -/
namespace PortEpoch.Physical.Schur
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open StencilPivotCursor (key Stable)
open PortScanArena (lift liftRun Arena limit)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open PortFreshBank (top)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t : Table} {u : Input F P} {x y z : Ctrl F P}
  {N R d r c k i j : Nat} {s s₁ s₂ : Store F}

open PortPivotBook (held)
open PortPrefix (Book Extends size)
open PortChart.Exit.Chronicle (Patch)
open PortClip (append receipt)
open FiveStore (Op)
variable {V : Book F P} {n : Nat}

def edits (s:Store F) (d r c:Nat) : List (Op F) :=
  [FivePivot.op (eval s) d r,.retireRow c,.retireCol c]

def journal (V:Book F P) (s:Store F) (d r c j:Nat) : Book F P :=
  {V with log:={V.log with edits:=V.log.edits++edits s d r c},resets:=V.resets+j}

theorem charged (s:Store F) (d r c:Nat) : Patch 3 0 (edits s d r c) :=
  ⟨Nat.le_refl _,Nat.le_refl _,rfl⟩

theorem extended (V:Book F P) (s:Store F) (d r c j:Nat) :
    Extends V (journal V s d r c j) ∧ size (journal V s d r c j)=size V+3 := by
  refine ⟨⟨rfl,⟨edits s d r c,rfl⟩,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _⟩,?_⟩
  simp only [journal,size,List.length_append,edits,List.length_cons,List.length_nil]
  omega

theorem Trail.logged (p:Trail n s d r c s₁ j) (old:held n V s) :
    held n (journal V s d r c j) s₁ := by
  obtain ⟨mid,two,l,m,h,op,u,v,eq⟩:=p.trace
  have actual:=(receipt (receipt (receipt old op).2 u).2 v).2
  simpa only [journal,edits,eq,append,List.append_assoc,List.cons_append,List.nil_append,
    Nat.add_assoc] using actual

#print axioms charged
#print axioms extended
#print axioms Trail.logged
end PortEpoch.Physical.Schur
