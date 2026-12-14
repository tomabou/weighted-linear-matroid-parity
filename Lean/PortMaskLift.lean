import PortMaskDrive
import PortChartGaugeBackupActual
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Protect the physical store, the exact ordered visit list and the arbitrary
    caller's high-memory controls across both backup runs and the mask lift. -/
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
variable {freshen : Bool} {p₀ : Nat×Nat}
variable {J' D' J₁ D₁ : Nat} {f : Nat→Gate Nat}
open PortGauge.Trim (Placement Words)
open ParityPrice (Lex)
variable {reg : PortGauge.Trim.Region} {chart : Proposal F (Lex P)}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
open PortChart (Labels)
open PortPivot (Bid)
open PortPrefix (Book)
open PortLedger (Record)
open PortWalkPath (Prepared)
open BoardCalendar (Log)
open PortBill (lines)
open PortTrace (Schedule)
variable {q : Log F P} {e : Record} {S : Labels} {v₀ : Book F P}
  {q₀ : Bid} {pool : List Nat}
open PortGauge.Trim
open PeelArray (Block)
open PortRoster.Picks (selected)

structure Stroke (t : Table) (u : Input F P) (reg : PortGauge.Trim.Region)
    (x y : Ctrl F P) : Prop where
  keep : ∀i,(i<10 ∨ i=22 ∨ 49≤i) → i≠control t u.n+14 →
    (i<reg.M ∨ reg.M+physical u.n≤i) → (i<reg.T ∨ reg.T+physical u.n≤i) →
    (i<reg.B ∨ reg.E<i) → (i<reg.X+physical u.n ∨ reg.A≤i) → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Stroke.join (a : Stroke t u reg x y) (b : Stroke t u reg y z) :
    Stroke t u reg x z :=
  ⟨fun i g k l p f j=>(b.keep i g k l p f j).trans (a.keep i g k l p f j),
    b.field.trans a.field,b.val.trans a.val,b.res.trans a.res⟩

theorem Stroke.ofDrive (a : Footprint t u reg x y)
    (b : reg.X+physical u.n≤reg.R) : Stroke t u reg x y :=
  ⟨fun i g k l p f j=>a.keep i g k l p f (by omega),a.field,a.val,a.res⟩

theorem Stroke.ofSave
    (a : Backup.Frame x y (Backup.base (physical u.n) reg)
      (Backup.base (physical u.n) reg+2*n))
    (b : Backup.room (physical u.n) reg n) (c : reg.R≤reg.A) :
    Stroke t u reg x y := by
  unfold Backup.room at b
  exact ⟨fun i g _ _ _ _ j=>a.ix i g (by unfold Backup.base;omega),
    a.field,a.value,a.result⟩

theorem Stroke.live (f : Stroke t u reg x y) (v : Geometry t u h reg x)
    (hm : 0<u.m) (le : u.m≤u.n) (liv : Live t u s x) : Live t u s y := by
  have m : reg.M=scratch t u:=v.place.mask
  have low : queueBase t u≤reg.M := by rw [m,scratch];omega
  have o:=v.place.order
  have floor:=Seed.floor t u
  have hd:=StencilPivotWindow.ceiling t
  have span:=PortGauge.Deck.span t u.n
  have sizes:=orderSize hm le t
  have top:=v.bound
  have sep:=v.sep
  refine StencilPivotWindow.keep liv ?_ (fun i _=>congrFun f.field i)
  intro i e
  change i<7 ∨ i=9 ∨ header t≤i ∧ i<key t u.n ∨ x.index (header t+1)≤i at e
  exact f.keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Stroke.copy (f : Stroke t u reg x y) (v : Geometry t u h reg x)
    (hm : 0<u.m) (le : u.m≤u.n) : PortCopyFrame.Frame t u x y := by
  have m : reg.M=scratch t u:=v.place.mask
  have low : queueBase t u≤reg.M := by rw [m,scratch];omega
  have o:=v.place.order
  have span:=PortGauge.Deck.span t u.n
  have floor:=Seed.floor t u
  have hd:=StencilPivotWindow.ceiling t
  have bot:=Seed.bottom t u.n
  have high:=Seed.scratchStop t u
  have b:=Seed.space t u hm le
  refine ⟨Nat.le_of_eq (f.keep _ (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)).symm,?_,f.res⟩
  intro i l r p
  exact f.keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Stroke.prepared (f : Stroke t u reg x y) (v : Geometry t u h reg x)
    (input : Prepared t u q₀ S v₀ s x r₀ q pool e) :
    Prepared t u q₀ S v₀ s y r₀ q pool e := by
  obtain ⟨hm,le⟩:=input.loaded.space.legal
  exact (f.copy v hm le).move input (f.live v hm le input.resident.buffer)

theorem Stroke.visits (f : Stroke t u reg x y) (v : Geometry t u h reg x)
    (hm : 0<u.m) (le : u.m≤u.n) (hi : L.length≤physical u.n)
    (data : Block x.index (queueBase t u) L) (len : x.index 22=L.length) :
    Block y.index (queueBase t u) L ∧ y.index 22=L.length := by
  have m : reg.M=queueBase t u+physical u.n:=v.place.mask
  have o:=v.place.order
  have span:=PortGauge.Deck.span t u.n
  have floor:=Seed.floor t u
  have hd:=StencilPivotWindow.ceiling t
  have high:=Seed.scratchStop t u
  have b:=Seed.space t u hm le
  unfold scratch at high
  exact ⟨data.copy (fun i l r=>f.keep _ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)),
    (f.keep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans len⟩

#print axioms Stroke.prepared
#print axioms Stroke.visits
end Masks
end PortTwin
