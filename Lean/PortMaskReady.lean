import PortMaskMeta
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The slot roster address is reconstructed by the original startup
decoder. Only the visit length, chart and control header are live inputs. -/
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

structure Fixed (x y : Ctrl F P) : Prop where
  keep : ∀k,k<10 ∨ k=22 ∨ 49≤k → y.index k=x.index k
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Fixed.trans (a : Fixed x y) (b : Fixed y z) : Fixed x z :=
  ⟨fun k l=>(b.keep k l).trans (a.keep k l),b.field.trans a.field,
    b.val.trans a.val,b.res.trans a.res⟩

theorem At.fixed (a : At x y) : Fixed x y := ⟨fun _ s=>a.keep _ (by omega),a.field,a.val,a.res⟩

def enter (t : Table) := (PortRoster.prep t ;;ₚ block [.mov 45 12]) ;;ₚ PortGauge.Reroll.seek t
def base := hop 34 1 1 ;;ₚ hop 26 12 2
def openUp (t : Table) := (enter t ;;ₚ setup) ;;ₚ base

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem enterRun (sc : Scalars P) (p : PortRoster.Layout t u x) (dim : x.index 1=physical u.n) :
    ∃ y,Runs sc u (enter t) x y (92*physical u.n+29) ∧ Fixed x y ∧
      y.index 45=extent t u ∧ y.index 35=control t u.n := by
  obtain ⟨v,r,f,h⟩ := PortRoster.prepRun sc p
  let w:=setI v 45 (v.index 12)
  have k : w.index 1=physical u.n := (f.same _ (by decide)).trans dim
  have role : w.index 45=extent t u := h.memory
  obtain ⟨y,g,c,s,b⟩:=PortGauge.Reroll.seekRun sc t u k
  have q : Runs sc u (block [.mov 45 12]) v w 1 := straight sc u v _
  refine ⟨y,((r.seq q).seq g).mono ?_,⟨?_,c.field.trans f.field,c.val.trans f.val,
    c.res.trans f.res⟩,(b _ (by decide) (by decide)).trans role,s⟩
  · unfold PortGauge.Reroll.seekFee physical;omega
  intro j side
  rw [b _ (by omega) (by omega),show w=setI v 45 (v.index 12) from rfl,
    set_ne _ _ (by omega),f.same _ (by omega)]

theorem baseRun (sc : Scalars P) (u : Input F P) (e : Start M T n B J E x)
    (size : x.index 1=N) (small : n≤N) (role : x.index 45=U) :
    ∃y,Runs sc u base x y (9*N+4) ∧ Fixed x y ∧ Head N M T U n B J E y := by
  let v:=jumped x 34 1 (x.index 1)
  let y:=jumped v 26 2 (v.index 12)
  have k : v.index 12=n:=e.src
  have keep (i : Nat) (l : i≠11) (b : i≠34) (c : i≠26) : y.index i=x.index i := by
    simp only [y,jumped,v];repeat rw [set_ne _ _ (by omega)]
  refine ⟨y,((hopRun sc u x 34 1 1 (by decide) (by decide) (by decide)).seq
    (hopRun sc u v 26 12 2 (by decide) (by decide) (by decide))).mono ?_,
    ⟨fun _ s=>keep _ (by omega) (by omega) (by omega),rfl,rfl,rfl⟩,
    ⟨?_,e.mask,?_,e.stop,role,e.dest,e.ptr,e.first⟩⟩
  · rw [k,size];omega
  · change v.index 26 + v.index 12*2=_
    rw [show v.index 26=0 from e.clear,k];omega
  change x.index 34+x.index 1*1=_
  rw [e.base,size,Nat.mul_one]

theorem openRun (sc : Scalars P) (p : PortRoster.Layout t u x) (dim : x.index 1=physical u.n)
    (a : Meta M T n B J E (control t u.n) x) (small : n≤physical u.n) :
    ∃y,Runs sc u (openUp t) x y (101*physical u.n+55) ∧ Fixed x y ∧
      Head (physical u.n) M T (extent t u) n B J E y := by
  have lo:=a.lo
  obtain ⟨v,b,g,r,q⟩:=enterRun sc p dim
  have e : Meta M T n B J E (control t u.n) v := a.keep (fun _ l _=>g.keep _ (by omega))
  obtain ⟨z,j,f,h,role⟩:=setupRun sc u e q
  have m:=g.trans f.fixed
  obtain ⟨y,u₁,d,head⟩:=baseRun sc u h ((m.keep _ (by decide)).trans dim) small (role.trans r)
  exact ⟨y,((b.seq j).seq u₁).mono (by omega),m.trans d,head⟩

#print axioms openRun
end Masks
end PortTwin
