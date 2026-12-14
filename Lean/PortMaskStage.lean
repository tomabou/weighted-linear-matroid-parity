import PortMaskPrime
import PortMaskWindow
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Compose the slot maximum, rewind sentinel, table compilation and
two deck pointers. The proof accounts for every header read. -/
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

structure Temp (N T Z E : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀i,(i<10 ∨ i=22 ∨ 49≤i) → i≠Z+14 → i≠E → (i<T ∨ T+N≤i) → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Temp.layout (b : Temp N T (control t u.n) E x y)
    (p : PortRoster.Layout t u x) (lo : control t u.n+16≤T) (hi : T≤E) :
    PortRoster.Layout t u y := by
  have h:=StencilPivotWindow.ceiling t
  have bot:=PortGauge.Reroll.controlEq t u.n
  have ar:=Seed.bottom t u.n
  have z:=PortGauge.Deck.span t u.n
  have az : archive t u.n+1<control t u.n+14 := by omega
  refine ⟨(b.keep _ (by omega) (by omega) (by omega) (by omega)).trans p.dim,
    (b.keep _ (by omega) (by omega) (by omega) (by omega)).trans p.pairs,p.small,?_⟩
  rw [b.keep _ (by omega) (by omega) (by omega) (by omega)]
  exact p.room

def stage (t : Table) := (prime t ;;ₚ init t) ;;ₚ openUp t
def stageFee (N : Nat) := 100*N+49+fee N+(101*N+55)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem stageRun (sc : Scalars P) (p : PortRoster.Layout t u x)
    (a : Support (physical u.n) (extent t u) L x)
    (words : Words x (control t u.n) reg)
    (lo : control t u.n+16≤reg.T) (hi : reg.T+2*physical u.n≤reg.E)
    (links : Raw (physical u.n) reg.T (Desk.spare L) w x) :
    ∃y,Runs sc u (stage t) x y (stageFee (physical u.n)) ∧
      Temp (physical u.n) reg.T (control t u.n) reg.E x y ∧
      Head (physical u.n) reg.M reg.T (extent t u) (Desk.spare L) reg.B reg.J reg.E y ∧
      Target (physical u.n) reg.M reg.T (Desk.spare L) w y ∧ y.index reg.E=reg.J := by
  have small:=spareLe a.bound
  have low:=PortGauge.Reroll.controlFloor t u.n
  obtain ⟨v,r,d⟩:=primeRun sc p a (E:=reg.E) (by omega) words.start words.stop
  have ctrl : Words v (control t u.n) reg := wordsKeep words (fun _ l e=>
    d.keep _ (by omega) (by omega) (by omega))
  have m : Meta reg.M reg.T (Desk.spare L) reg.B reg.J reg.E (control t u.n) v :=
    ⟨⟨low,ctrl.rows,ctrl.mask,d.bound⟩,ctrl.start,ctrl.stop,ctrl.old⟩
  have raw : Raw (physical u.n) reg.T (Desk.spare L) w v := links.keep
    (fun _ l e=>d.keep _ (by omega) (by omega) (by omega))
  have size:=(d.keep 1 (by decide) (by omega) (by omega)).trans a.dim
  obtain ⟨b,g,e,s⟩:=initRun sc t u m.toHeader size small raw
  have mid : Temp (physical u.n) reg.T (control t u.n) reg.E x b :=
    ⟨fun i k u v w=>(e.keep _ (by omega) w).trans (d.keep i k u v),
      e.field.trans d.field,e.val.trans d.val,e.res.trans d.res⟩
  have nb := mid.layout p lo (by omega)
  have dimension := (mid.keep 1 (by decide) (by omega) (by omega) (by omega)).trans a.dim
  have mt : Meta reg.M reg.T (Desk.spare L) reg.B reg.J reg.E (control t u.n) b :=
    m.keep (fun _ j l=>e.keep _ (by omega) (by omega))
  obtain ⟨y,l,f,h⟩:=openRun sc nb dimension mt small
  refine ⟨y,(r.seq g).seq l,⟨fun i j k o v=>(f.keep _ j).trans (mid.keep _ j k o v),
    f.field.trans mid.field,f.val.trans mid.val,f.res.trans mid.res⟩,h,
    s.keep (fun _ k _=>f.keep _ (by omega)),?_⟩
  rw [f.keep _ (by omega),e.keep _ (by omega) (by omega),d.endAt]

#print axioms stageRun
end Masks
end PortTwin
