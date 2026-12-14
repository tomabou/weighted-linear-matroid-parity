import PortMaskChoose
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Publish orientation words and role-independent scratch address.
The mask address at +3 is *not* overwritten; the matching words
at +4,+5 are left free for the already-verified crossing selector. -/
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
open PortChart.Replay (many manyRun)

def putAt (i : Nat) := block [.save 47 i,.inc 47]
def stamp := (((putAt 18 ;;ₚ putAt 19) ;;ₚ putAt 20) ;;ₚ many 47 3) ;;ₚ putAt 27

structure Pin (J v : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀k,k≠47 → k≠J → y.index k=x.index k
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
  data : y.index J=v
  next : y.index 47=J+1

structure Printed (M J : Nat) (p : Gate Nat) (x y : Ctrl F P) : Prop where
  keep : ∀k,k≠47 → (k<J ∨ J+7≤k ∨ k=J+3) → y.index k=x.index k
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
  tip : y.index J=PortTwin.tip p
  bud : y.index (J+1)=PortTwin.bud p
  mode : y.index (J+2)=(!p.tipRow).toNat
  work : y.index (J+6)=M
  next : y.index 47=J+7

theorem Printed.head (v : Printed M J p x y)
    (h : Head N M T U n J E E₀ x) (lo : 49≤J) : Head N M T U n (J+7) E E₀ y :=
  ⟨(v.keep _ (by decide) (by omega)).trans h.size,
    (v.keep _ (by decide) (by omega)).trans h.work,
    (v.keep _ (by decide) (by omega)).trans h.link,
    (v.keep _ (by decide) (by omega)).trans h.done,
    (v.keep _ (by decide) (by omega)).trans h.role,
    (v.keep _ (by decide) (by omega)).trans h.map,
    v.next,(v.keep _ (by decide) (by omega)).trans h.stop⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem putRun (sc : Scalars P) (u : Input F P) (lo : 49≤J) (cur : x.index 47=J)
    (val : x.index i=v) :
    ∃y,Runs sc u (putAt i) x y 2 ∧ Pin J v x y := by
  let y:=after sc x [.save 47 i,.inc 47]
  refine ⟨y,straight sc u x _,⟨?_,rfl,rfl,rfl,?_,?_⟩⟩
  · intro j l h
    simp only [y,after,act,cur];repeat rw [set_ne _ _ (by omega)]
  · simp [y,after,act,setI,put,val,cur,show J≠47 by omega]
  simp [y,after,act,setI,put,cur,show 47≠J by omega]

theorem stampRun (sc : Scalars P) (u : Input F P) (lo : 49≤J) (cur : x.index 47=J)
    (mask : x.index 27=M) (e : Oriented p x) :
    ∃y,Runs sc u stamp x y 11 ∧ Printed M J p x y := by
  obtain ⟨b,r₁,a⟩:=putRun sc u lo cur e.top
  obtain ⟨c,r₂,q⟩:=putRun sc u (by omega) a.next ((a.keep 19 (by decide) (by omega)).trans e.base)
  obtain ⟨d,r₃,g⟩:=putRun sc u (by omega) q.next ((q.keep 20 (by decide) (by omega)).trans
    ((a.keep 20 (by decide) (by omega)).trans e.rev))
  let z:=setI d 47 (d.index 47+3)
  have keep (k : Nat) (h : k≠47) : z.index k=d.index k := set_ne _ _ h
  have prior (k : Nat) (h : k≠47) (s : k<J ∨ J+3≤k) : z.index k=x.index k :=
    (keep k h).trans ((g.keep _ h (by omega)).trans
      ((q.keep _ h (by omega)).trans (a.keep _ h (by omega))))
  have ptr : z.index 47=J+6 := by rw [set_eq,g.next]
  obtain ⟨y,r₄,f⟩:=putRun sc u (by omega) ptr ((prior 27 (by decide) (by omega)).trans mask)
  refine ⟨y,(((r₁.seq r₂).seq r₃).seq (manyRun sc u d 47 3)).seq r₄,
    ⟨fun k h s=>(f.keep _ h (by omega)).trans (prior _ h (by omega)),
      f.field.trans (g.field.trans (q.field.trans a.field)),
      f.val.trans (g.val.trans (q.val.trans a.val)),f.res.trans (g.res.trans (q.res.trans a.res)),
      ?_,?_,?_,f.data,f.next⟩⟩
  · rw [f.keep _ (by omega) (by omega),keep _ (by omega),g.keep _ (by omega) (by omega),
      q.keep _ (by omega) (by omega),a.data]
  · rw [f.keep _ (by omega) (by omega),keep _ (by omega),g.keep _ (by omega) (by omega),q.data]
  rw [f.keep _ (by omega) (by omega),keep _ (by omega),g.data]

#print axioms stampRun
end Masks
end PortTwin
