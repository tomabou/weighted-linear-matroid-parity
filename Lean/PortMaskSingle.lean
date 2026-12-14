import PortMaskHouse
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A single complete in-place lift of a raw cut set, with its two
strict side counters and an exact frame across both transient writes. -/
namespace PortTwin
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live Returned)
open PortGauge.Deck (Gap Guard Anchor Saved Changes Still Focus Source Copy key steer steerFee)
open StencilGaugeLane (flags)
open ParityPeelPass (Gate)
open ParityInstall (Tags write build)
open PortChart.Replay (Untouched)
set_option maxHeartbeats 1900000
set_option maxRecDepth 6300
set_option linter.unusedSectionVars false

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {N M A J E k i j n : Nat} {ps : List (Gate Nat)} {p : Gate Nat}
    {a : Tags Nat} {m : Nat→Nat} {s s₁ s₂ : Store F} {l : Nat}
    {col rev : Bool}


namespace Masks
open PortChart.Exit (Harvest Books)
open ForestLine.Executable (Desk Proposal)
open PortGauge.Reroll (control)
open PortTwin.Seed (scratch)
open PortClipVacant (Pair Zero)
variable {h : Harvest F P} {w : Books P} {v b d r T U B Z H D N₀ W Q : Nat}
  {keys L X Y : List Nat} {g : Nat→Bool}
open PortRoster (Roster Encoded Shows Slot)
variable {r₀ : Roster} {T₀ : Nat}
open PortChart.Replay (hop jumped hopRun)

variable {E₀ : Nat}

theorem Closed.house (p : Closed N M T U n J E E₀ D k w X Y x y)
    (a : House N M T U n w X Y x) (hi : T+2*N≤D) : House N M T U n w X Y y := by
  have lo:=a.lo
  have mid:=a.mid
  have bank:=a.bank
  exact a.keep (fun i l h=>p.back.keep _ (by omega) (by omega) (by omega))
    (p.back.keep _ (by decide) (by omega) (by omega))

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem singleRun (sc : Scalars P) (u : Input F P) (a : House N M T U n w X Y x)
    (q : Head N M T U n J E E₀ x) (lo : T+2*N≤J)
    (dst : x.index (J+3)=D) (hi : J+7≤D)
    (raw : ∀i<N,x.index (D+i)=(w.sets k i).toNat) :
    ∃y,Runs sc u single x y (29*N+19) ∧ Closed N M T U n J E E₀ D k w X Y x y := by
  have floor:=a.lo
  have mid:=a.mid
  have bank:=a.bank
  obtain ⟨v,r,f,h,d⟩:=originRun sc u q (by omega) dst a.lo (by omega) a.dim raw
  obtain ⟨z,p,c⟩:=PortGauge.Deck.copyRun sc u d.source
  have live := h.keep (y:=z) (fun i s=>c.patch.keep _ (by omega) (by omega))
  have reg (j : Nat) (l : j<11 ∨ j=22 ∨ 49≤j) (b : j<M ∨ M+N≤j) :
      z.index j=x.index j := (c.patch.keep _ (by omega) b).trans (f.keep _ l)
  have up : House N M T U n w X Y z := a.keep
    (fun _ l _=>reg _ (by omega) (by omega)) (reg _ (by decide) (by omega))
  have b : TableData N M T U D n k w X Y z :=
    ⟨up.map,floor,mid,bank,by omega,c.data,up.rows,up.cols,up.dim⟩
  obtain ⟨y,g,e⟩ := gatherRun sc u b a.nd a.small
    ((c.patch.keep _ (by decide) (by omega)).trans d.map)
    ((c.patch.keep _ (by decide) (by omega)).trans d.role)
    ((c.patch.keep _ (by decide) (by omega)).trans d.dest)
  have z₀ := e.frame
  refine ⟨y,((r.seq p).seq g).mono (by omega),⟨?_,z₀.field.trans (c.patch.mem.trans f.field),
    z₀.val.trans (c.patch.value.trans f.val),z₀.res.trans (c.patch.result.trans f.res)⟩,
    live.keep (fun _ h=>e.saved _ (by omega) (by omega)),e.data,e.rows,e.cols⟩
  exact fun j l b q=>(z₀.keep _ l q).trans (reg _ l b)

#print axioms singleRun
#print axioms Closed.house
end Masks
end PortTwin
