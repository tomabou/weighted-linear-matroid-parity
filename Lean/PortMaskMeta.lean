import PortMaskWalk
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Read the old strip start, split pointer, end, scratch mask and
temporary pointer bank out of the same control header as the gauge pass. -/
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
open PortChart.Replay (many manyRun)

structure Meta (M T n B J E Z : Nat) (x : Ctrl F P) : Prop extends Header Z T M n x where
  split : x.index Z=J
  endAt : x.index (Z+1)=E
  beginAt : x.index (Z+2)=B

theorem Meta.keep (a : Meta M T n B J E Z x)
    (pass : ∀i,Z≤i → i≤Z+14 → y.index i=x.index i) : Meta M T n B J E Z y :=
  ⟨⟨a.lo,(pass _ (by omega) (by omega)).trans a.tmp,
    (pass _ (by omega) (by omega)).trans a.mask,(pass _ (by omega) (by omega)).trans a.bound⟩,
    (pass _ (by omega) (by omega)).trans a.split,(pass _ (by omega) (by omega)).trans a.endAt,
    (pass _ (by omega) (by omega)).trans a.beginAt⟩

def front := block [.get 48 35,.inc 35,.get 36 35,.inc 35,.get 47 35]
def banks := block [.inc 35,.get 27 35,.inc 35,.get 46 35,.mov 34 46]
def gap := block [.get 12 35,.lit 26 0]
def setup := ((front ;;ₚ banks) ;;ₚ many 35 10) ;;ₚ gap

structure Start (M T n B J E : Nat) (x : Ctrl F P) : Prop where
  src : x.index 12=n
  clear : x.index 26=0
  mask : x.index 27=M
  base : x.index 34=T
  stop : x.index 36=E
  dest : x.index 46=T
  ptr : x.index 47=B
  first : x.index 48=J

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem frontRun (sc : Scalars P) (u : Input F P) (a : Meta M T n B J E Z x)
    (read : x.index 35=Z) :
    ∃y,Runs sc u front x y 5 ∧
      (∀k,k≠35 → k≠36 → k≠47 → k≠48 → y.index k=x.index k) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result ∧
      y.index 35=Z+2 ∧ y.index 36=E ∧ y.index 47=B ∧ y.index 48=J := by
  have lo:=a.lo
  let y:=after sc x [.get 48 35,.inc 35,.get 36 35,.inc 35,.get 47 35]
  refine ⟨y,straight sc u x _,?_,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · intro i h l r p
    simp only [y,after,act];repeat rw [set_ne _ _ (by omega)]
  · simp [y,after,act,setI,put,read]
  · simp [y,after,act,setI,put,read,a.endAt,show Z+1≠48 by omega,show Z+1≠35 by omega]
  · simp [y,after,act,setI,put,read,a.beginAt,show Z+2≠48 by omega,show Z+2≠35 by omega,
      show Z+2≠36 by omega]
  simp [y,after,act,setI,put,read,a.split]

theorem banksRun (sc : Scalars P) (u : Input F P) (a : Meta M T n B J E Z x)
    (read : x.index 35=Z+2) :
    ∃y,Runs sc u banks x y 5 ∧
      (∀k,k≠27 → k≠34 → k≠35 → k≠46 → y.index k=x.index k) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result ∧
      y.index 35=Z+4 ∧ y.index 27=M ∧ y.index 34=T ∧ y.index 46=T := by
  have lo:=a.lo
  let y:=after sc x [.inc 35,.get 27 35,.inc 35,.get 46 35,.mov 34 46]
  have p : y.index 46=T := by
    simp [y,after,act,setI,put,read,a.tmp,show Z+4≠35 by omega,show Z+4≠27 by omega]
  refine ⟨y,straight sc u x _,?_,rfl,rfl,rfl,?_,?_,p,p⟩
  · intro i h l r s
    simp only [y,after,act];repeat rw [set_ne _ _ (by omega)]
  · simp [y,after,act,setI,put,read]
  simp [y,after,act,setI,put,read,a.mask,show Z+3≠35 by omega]

theorem setupRun (sc : Scalars P) (u : Input F P) (a : Meta M T n B J E Z x)
    (read : x.index 35=Z) :
    ∃y,Runs sc u setup x y 22 ∧ At x y ∧ Start M T n B J E y ∧ y.index 45=x.index 45 := by
  have lo:=a.lo
  obtain ⟨v,r,f,a₁,b₁,c₁,origin,stop,here,first⟩:=frontRun sc u a read
  have pass : Meta M T n B J E Z v := a.keep (fun _ l _=>f _ (by omega) (by omega)
    (by omega) (by omega))
  obtain ⟨z,p,g,a₂,b₂,c₂,h,w,l,d⟩:=banksRun sc u pass origin
  let m:=setI z 35 (z.index 35+10)
  have pos : m.index 35=Z+14 := by rw [set_eq,h]
  have bound : m.index (m.index 35)=n := by
    rw [pos,set_ne _ _ (by omega),g _ (by omega) (by omega) (by omega) (by omega),pass.bound]
  let y:=after sc m [.get 12 35,.lit 26 0]
  have e : Runs sc u gap m y 2:=straight sc u m _
  have keep (i : Nat) (side : i<11 ∨ i=22 ∨ i=45 ∨ 49≤i) : y.index i=x.index i := by
    simp only [y,m,after,act];repeat rw [set_ne _ _ (by omega)]
    rw [g _ (by omega) (by omega) (by omega) (by omega),f _ (by omega) (by omega) (by omega) (by omega)]
  exact ⟨y,((r.seq p).seq (manyRun sc u z 35 10)).seq e,
    ⟨fun _ s=>keep _ (by omega),a₂.trans a₁,b₂.trans b₁,c₂.trans c₁⟩,
    ⟨bound,rfl,w,l,(g _ (by decide) (by decide) (by decide) (by decide)).trans stop,d,
      (g _ (by decide) (by decide) (by decide) (by decide)).trans here,
      (g _ (by decide) (by decide) (by decide) (by decide)).trans first⟩,keep 45 (by decide)⟩

#print axioms setupRun
end Masks
end PortTwin
