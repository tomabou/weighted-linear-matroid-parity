import PortEpochDoorRelease
import BoardChronicleLocker
namespace PortEpoch.Physical.Door
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Replay (Untouched)
open PortScanArena (Arena)
open PortFreshBank (Space)
open TensorBlocks (Table)
open StencilPort (header)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F P:Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {u:Input F P} {x y z:Ctrl F P} {t:Table} {N R p:Nat} {ks:List Nat}
    {s:FiveStore.Store F}

open PortScrub (atRun atStep)
open PortScanArena (limit mark Protected)
open PortClip (Live)
open PortFreshBank (top)
variable {j d r c K:Nat} {s₁:FiveStore.Store F}
open RollKernel (Recipe)
open FiveStore (eval)
open Schur (Issued Trail)
open StencilPivotCursor (Stable key)
open StencilStartup (directory)
open PortChart (tape)
open PortChart.Exit (Books)
open PortGauge.Trim.Yard.Files (zeroCell)
open Reader.Bit (release readRelease qblock)
open Reader (Quiet)
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] {M S T U k q:Nat} {w:Books P}

def pin : List Atom :=
  [.mov 43 30,.mov 44 31,.mov 45 32,.mov 46 33,.mov 47 34,.mov 48 35]

def openPins : List Atom :=
  [.mov 30 43,.mov 31 44,.mov 32 45,.mov 33 46,.mov 34 47,.mov 35 48]

def control := (block pin ;;ₚ Reader.Bit.release) ;;ₚ block openPins

def controlFee (n:Nat):=48*physical n+36

def hints : List Nat := [30,31,32,33,34,35,42]

theorem pins (sc:Scalars P) (h:Quiet (after sc x pin) y 10 35) :
    ∀i∈hints,(after sc y openPins).index i=x.index i := by
  intro i m
  simp only [hints,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [openPins,after,act,setI,put]
    rw [h.same _ (by decide)]
    simp [pin,after,act,setI,put]

structure Checked (x y:Ctrl F P) (w:Books P) (k:Nat) : Prop where
  quiet:Quiet x y 10 49
  clues:∀i∈hints,y.index i=x.index i
  row:y.index 22=(w.link k).1
  col:y.index 23=(w.link k).2
  owner:y.index 24=w.stalk k

theorem checked (sc:Scalars P) (u:Input F P) (sz:x.index 1=physical u.n)
    (inputs:x.index 42=mark u.n R) (lo:128≤R)
    (pointer:x.index (zeroCell R (physical u.n))=S)
    (data:PortGauge.Trim.Yard.Files.Saved x (physical u.n) S M T U w k q)
    (lc:128≤S) (lm:128≤M) (small:(w.link k).1<physical u.n) :
    ∃ y,Runs sc u control x y (controlFee u.n) ∧ Checked x y w k := by
  let a:=after sc x pin
  have r:Quiet x a 43 49:=qblock sc x pin (by decide)
  have f : PortGauge.Trim.Yard.Files.Saved a (physical u.n) S M T U w k q :=
    data.move (fun _ _ _=>r.same _ (by omega)) (fun _ _ _=>r.same _ (by omega)) rfl
  obtain ⟨b,s₀,h,row,col,owner⟩:=readRelease sc u ((r.same 1 (by decide)).trans sz)
    ((r.same 42 (by decide)).trans inputs) lo ((r.same _ (by unfold zeroCell;omega)).trans pointer)
    f lc lm small
  have m:Quiet b (after sc b openPins) 30 36:=qblock sc b openPins (by decide)
  refine ⟨_,(((straight sc u x pin).seq s₀).seq (straight sc u b openPins)).mono ?_,
    ⟨m.vals.trans (h.vals.trans r.vals),m.field.trans (h.field.trans r.field),
     m.res.trans (h.res.trans r.res),?_⟩,pins sc h,
     (m.same _ (by decide)).trans row,(m.same _ (by decide)).trans col,
     (m.same _ (by decide)).trans owner⟩
  · simp only [controlFee,pin,openPins,List.length_cons,List.length_nil];omega
  intro i mi
  exact (m.same _ (by omega)).trans ((h.same _ (by omega)).trans (r.same _ (by omega)))

#print axioms checked
end PortEpoch.Physical.Door
