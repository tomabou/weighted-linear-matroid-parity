import PortMaskBasics
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The old link pairs are read literally from the upper temporary bank.
The lower bank holds an address shared across *all* subsequent mask passes.
Inactive keys are deliberately included; the definition of copied is total. -/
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
open PortChart.Replay (hop jumped hopRun)

structure Raw (N T n : Nat) (w : Books P) (x : Ctrl F P) : Prop where
  lo : 49≤T
  pair : ∀j, j+n<N/2 → x.index (T+N+2*j)=(w.link j).1 ∧
    x.index (T+N+2*j+1)=(w.link j).2
  room : ∀j,j+n<N/2 → (w.link j).1<N ∧ (w.link j).2<N
  even : N%2=0

theorem Raw.cell (a : Raw N T n w x) (h : i<N) (e : 2*n≤i) :
    x.index (T+N+(i-2*n))=w.copied n i ∧ w.copied n i<N := by
  have even := a.even
  have q : i/2-n+n<N/2 := by omega
  obtain ⟨r,c⟩:=a.pair _ q
  obtain ⟨l,d⟩:=a.room _ q
  rw [Books.copied,if_neg (by omega)]
  split
  · rw [show i-2*n=2*(i/2-n) by omega]
    exact ⟨r,l⟩
  rw [show T+N+(i-2*n)=T+N+2*(i/2-n)+1 by omega]
  exact ⟨c,d⟩

def input := block [.get 16 13,.inc 13,.mov 17 27] ;;ₚ hop 17 16 1
def locate := fork (.le 15 14) input (block [.mov 17 12])

structure Origin (N M T n i : Nat) (x : Ctrl F P) : Prop where
  raw : x.index 13=T+N+(i-2*n)
  dst : x.index 12=M+i
  idx : x.index 14=i
  first : x.index 15=2*n
  mask : x.index 27=M

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem locateRun (sc : Scalars P) (u : Input F P) (a : Raw N T n w x)
    (q : Origin N M T n i x) (h : i<N) :
    ∃ y,Runs sc u locate x y (N*4+8) ∧ Untouched x y 11 17 ∧
      (∀k,k≠11 → k≠13 → k≠16 → k≠17 → y.index k=x.index k) ∧
      y.index 13=T+N+(i+1-2*n) ∧ y.index 17=M+w.copied n i := by
  by_cases g : 2*n≤i
  · have test₁ : test x (.le 15 14) := by rw [test,q.first,q.idx];exact g
    obtain ⟨read,small⟩ := a.cell h g
    let m:= after sc x [.get 16 13,.inc 13,.mov 17 27]
    have first : Runs sc u (block [.get 16 13,.inc 13,.mov 17 27]) x m 3 := straight sc u x _
    have r : m.index 16=w.copied n i := by simp [m,after,act,setI,put,q.raw,read]
    have l : m.index 17=M := q.mask
    let y:=jumped m 17 1 (m.index 16)
    have keep (k : Nat) (a : k≠11) (b : k≠13) (c : k≠16) (d : k≠17) :
        y.index k=x.index k := by
      simp only [y,jumped,m,after,act];repeat rw [set_ne _ _ (by omega)]
    have p : Runs sc u input x y (3+(m.index 16*(1+3)+2)) := first.seq
      (hopRun sc u m 17 16 1 (by decide) (by decide) (by decide))
    refine ⟨y,(Runs.yes test₁ p (block [.mov 17 12])).mono ?_,
      ⟨fun _ e=>keep _ (by omega) (by omega) (by omega) (by omega),rfl,rfl,rfl⟩,keep,?_,?_⟩
    · rw [r];omega
    · change x.index 13+1=_
      rw [q.raw];omega
    change m.index 17 + m.index 16*1=_
    rw [r,l,Nat.mul_one]
  have t : ¬test x (.le 15 14) := by rw [test,q.first,q.idx];exact g
  let y:=setI x 17 (x.index 12)
  refine ⟨y,(Runs.no t (straight sc u x [.mov 17 12]) input).mono ?_,
    ⟨fun _ l=>set_ne _ _ (by omega),rfl,rfl,rfl⟩,fun _ _ _ _ b=>set_ne _ _ b,?_,?_⟩
  · change 3≤_;omega
  · change x.index 13=_
    rw [q.raw];omega
  change x.index 12=_
  rw [q.dst,w.here _ (by omega)]

#print axioms Raw.cell
#print axioms locateRun
end Masks
end PortTwin
