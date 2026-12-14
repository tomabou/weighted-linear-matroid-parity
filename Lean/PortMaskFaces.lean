import PortMaskResolve
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The sign of the first lifted endpoint chooses the actual tip;
the comparison of the two populations separately chooses pivot orientation. -/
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

def face := (loc ;;ₚ hop 37 13 1) ;;ₚ block [.get 15 37,.lit 16 0]
def forward := block [.mov 18 13,.mov 19 14,.lit 20 0]
def backward := block [.mov 18 14,.mov 19 13,.lit 20 1]
def orientLabels := fork (.le 15 16) backward forward
def orientMode (freshen : Bool) := if freshen then
  fork (.le 24 25) (block [.lit 20 1]) (block [.lit 20 0]) else skip

structure Pinned (p₀ : Nat×Nat) (g : Nat→Bool) (x : Ctrl F P) : Prop where
  tip : x.index 18=first p₀ g
  bud : x.index 19=second p₀ g
  mode : x.index 20=(!(g p₀.1)).toNat

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem faceRun (sc : Scalars P) (u : Input F P)
    (cur : x.index 47=J) (high : 49≤J) (dst : x.index (J+3)=D)
    (bits : ∀j<N,x.index (D+j)=(g j).toNat) (hi : 49≤D)
    (left : x.index 13=i) (small : i<N) :
    ∃y,Runs sc u face x y (4*N+9) ∧ At x y ∧
      (∀j,j≠11 → j≠37 → j≠15 → j≠16 → y.index j=x.index j) ∧
      y.index 15=(g i).toNat ∧ y.index 16=0 := by
  obtain ⟨v,r,f,b,d⟩:=locRun sc u cur high dst
  have l := (b _ (by decide)).trans left
  let m:=jumped v 37 1 (v.index 13)
  have p : Runs sc u (hop 37 13 1) v m (v.index 13*(1+3)+2) :=
    hopRun sc u v 37 13 1 (by decide) (by decide) (by decide)
  have m37 : m.index 37=D+i := by
    change v.index 37+v.index 13*1=_
    rw [d,l,Nat.mul_one]
  have mbit : m.index (m.index 37)=(g i).toNat := by
    rw [m37,show m=jumped v 37 1 (v.index 13) from rfl,jumped,
      set_ne _ _ (by omega),set_ne _ _ (by omega),b _ (by omega),bits _ small]
  let y:=after sc m [.get 15 37,.lit 16 0]
  have k (j : Nat) (j1 : j≠11) (j2 : j≠37) (j3 : j≠15) (j4 : j≠16) :
      y.index j=x.index j := by
    simp only [y,after,act,m,jumped];repeat rw [set_ne _ _ (by omega)]
    exact b _ j2
  refine ⟨y,((r.seq p).seq (straight sc u m [.get 15 37,.lit 16 0])).mono ?_,
    ⟨fun _ h=>k _ (by omega) (by omega) (by omega) (by omega),f.field,f.val,f.res⟩,k,mbit,rfl⟩
  change 5+(v.index 13*(1+3)+2)+2≤_;rw [l];omega

theorem labelsRun (sc : Scalars P) (u : Input F P)
    (left : x.index 13=p₀.1) (right : x.index 14=p₀.2)
    (mem : x.index 15=(g p₀.1).toNat) (zero : x.index 16=0) :
    ∃y,Runs sc u orientLabels x y 5 ∧ Untouched x y 18 20 ∧ Pinned p₀ g y := by
  cases e : g p₀.1
  · have pass : test x (.le 15 16) := by rw [test,mem,zero,e];decide
    let y:=after sc x [.mov 18 14,.mov 19 13,.lit 20 1]
    have p : Runs sc u backward x y 3:=straight sc u x _
    refine ⟨y,(Runs.yes pass p forward).mono (by decide),⟨?_,rfl,rfl,rfl⟩,
      ⟨by rw [first,e];exact right,by rw [second,e];exact left,by rw [e];rfl⟩⟩
    intro i h
    simp only [y,after,act];repeat rw [set_ne _ _ (by omega)]
  have pass : ¬test x (.le 15 16) := by rw [test,mem,zero,e];decide
  let y:=after sc x [.mov 18 13,.mov 19 14,.lit 20 0]
  have p : Runs sc u forward x y 3:=straight sc u x _
  refine ⟨y,Runs.no pass p backward,⟨?_,rfl,rfl,rfl⟩,
    ⟨by rw [first,e];exact left,by rw [second,e];exact right,by rw [e];rfl⟩⟩
  intro i h
  simp only [y,after,act];repeat rw [set_ne _ _ (by omega)]

theorem modeRun (sc : Scalars P) (u : Input F P) (q : Pinned p₀ g x)
    (rows : x.index 24=(X.filter g).length) (cols : x.index 25=(Y.filter g).length)
    (freshen : Bool) :
    ∃y,Runs sc u (orientMode freshen) x y 3 ∧ Untouched x y 20 20 ∧
      y.index 20=(!(up p₀ g freshen X Y)).toNat := by
  cases freshen
  · exact ⟨x,(Runs.skip sc u _).mono (by decide),⟨fun _ _=>rfl,rfl,rfl,rfl⟩,q.mode⟩
  by_cases h : test x (.le 24 25)
  · have e : ¬(Y.filter g).length<(X.filter g).length := by rw [test,rows,cols] at h;omega
    exact ⟨setI x 20 1,(Runs.yes h (straight sc u x [.lit 20 1]) (block [.lit 20 0])).mono
      (by decide),⟨fun _ l=>set_ne _ _ (by omega),rfl,rfl,rfl⟩,by simp [setI,put,up,e]⟩
  have e : (Y.filter g).length<(X.filter g).length := by rw [test,rows,cols] at h;omega
  exact ⟨setI x 20 0,Runs.no h (straight sc u x [.lit 20 0]) (block [.lit 20 1]),
    ⟨fun _ l=>set_ne _ _ (by omega),rfl,rfl,rfl⟩,by simp [setI,put,up,e]⟩

#print axioms faceRun
#print axioms labelsRun
#print axioms modeRun
end Masks
end PortTwin
