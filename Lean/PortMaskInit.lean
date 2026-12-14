import PortMaskCompile
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The initial registers of the address compiler are produced
from the chart's control header, not supplied by the proof. -/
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
set_option maxHeartbeats 440000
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

open PortChart.Replay (many manyRun)

structure Header (Z T M n : Nat) (x : Ctrl F P) : Prop where
  lo : 49≤Z
  tmp : x.index (Z+4)=T
  mask : x.index (Z+3)=M
  bound : x.index (Z+14)=n

def look := block [.get 27 35,.inc 35,.get 46 35,.mov 12 27,.mov 13 46,.lit 14 0,.lit 15 0]
def prepare (t : Table) := ((PortGauge.Reroll.seek t ;;ₚ many 35 3) ;;ₚ look)
  ;;ₚ (((many 35 10 ;;ₚ block [.get 16 35]) ;;ₚ hop 13 1 1) ;;ₚ hop 15 16 2)
def init (t : Table) := prepare t ;;ₚ compile
def fee (N : Nat) := 56*N+28+compileFee N

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

structure At (s t : Ctrl F P) : Prop where
  keep : ∀k,(k<11 ∨ k=22 ∨ 49≤k) → t.index k=s.index k
  field : t.field=s.field
  val : t.value=s.value
  res : t.result=s.result

theorem lookRun (sc : Scalars P) (u : Input F P)
    (lo : 49≤Z) (v35 : x.index 35=Z+3)
    (v3 : x.index (Z+3)=M) (v4 : x.index (Z+4)=T) :
    ∃ y,Runs sc u look x y 7 ∧ At x y ∧
      y.index 35=Z+4 ∧ y.index 46=T ∧ y.index 27=M ∧ y.index 12=M ∧
      y.index 13=T ∧ y.index 14=0 ∧ y.index 15=0 := by
  let w := after sc x [.get 27 35,.inc 35,.get 46 35,.mov 12 27,.mov 13 46,.lit 14 0,.lit 15 0]
  have e : Runs sc u look x w 7 := straight sc u x _
  have w27 : w.index 27=M := by simp [w,after,act,setI,put,v35,v3]
  have w35 : w.index 35=Z+4 := by simp [w,after,act,setI,put,v35]
  have w46 : w.index 46=T := by
    simp [w,after,act,setI,put,v35,v4,show Z+3+1≠27 by omega,
      show Z+3+1≠35 by omega,show Z+3+1=Z+4 by omega]
  refine ⟨w,e,⟨?_,rfl,rfl,rfl⟩,w35,w46,w27,w27,w46,rfl,rfl⟩
  intro k h
  simp only [w,after,act];repeat rw [set_ne _ _ (by omega)]

theorem endRun (sc : Scalars P) (u : Input F P)
    (lo : 49≤Z) (ptr : x.index 35=Z+4) (h : x.index (Z+14)=n)
    (dst : x.index 46=T) (work : x.index 27=M) (m : x.index 12=M)
    (r : x.index 13=T) (z₁ : x.index 14=0) (z₂ : x.index 15=0)
    (size : x.index 1=N) (hn : n≤N) :
    ∃ y, Runs sc u (((many 35 10 ;;ₚ block [.get 16 35]) ;;ₚ hop 13 1 1) ;;ₚ hop 15 16 2)
      x y (9*N+15) ∧ At x y ∧ Origin N M T n 0 y ∧ y.index 46=T := by
  let d := setI x 35 (x.index 35+10)
  have d35 : d.index 35=Z+14 := by rw [set_eq,ptr]
  have d14 : d.index (Z+14)=n := (set_ne _ _ (by omega)).trans h
  let b:=setI d 16 (d.index (d.index 35))
  have b16 : b.index 16=n := by rw [set_eq,d35,d14]
  have b1 : b.index 1=N := size
  let c:=jumped b 13 1 (b.index 1)
  let y:=jumped c 15 2 (c.index 16)
  have r₁ : Runs sc u (block [.get 16 35]) d b 1:=straight sc u d _
  have r₂ := hopRun sc u b 13 1 1 (by decide) (by decide) (by decide)
  have r₃ := hopRun sc u c 15 16 2 (by decide) (by decide) (by decide)
  have c16 : c.index 16=n:=b16
  refine ⟨y,((((manyRun sc u x 35 10).seq r₁).seq r₂).seq r₃).mono ?_,
    ⟨?_,rfl,rfl,rfl⟩,⟨?_,m,z₁,?_,work⟩,dst⟩
  · rw [b1,c16];omega
  · intro k hk
    simp only [y,c,jumped,b,d];repeat rw [set_ne _ _ (by omega)]
  · change b.index 13 + b.index 1*1=_
    have b13 : b.index 13=T:=r
    rw [b1,b13];omega
  change c.index 15 + c.index 16*2=_
  rw [c16,show c.index 15=0 from z₂];omega

theorem prepareRun (sc : Scalars P) (t : Table) (u : Input F P)
    (a : Header (control t u.n) T M n x) (size : x.index 1=physical u.n)
    (hn : n≤physical u.n) :
    ∃ y,Runs sc u (prepare t) x y (56*physical u.n+28) ∧
      (∀k,(k<11 ∨ k=22 ∨ 49≤k) → y.index k=x.index k) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result ∧
      Origin (physical u.n) M T n 0 y ∧ y.index 46=T := by
  obtain ⟨z,r,f,ptr,fix⟩ := PortGauge.Reroll.seekRun sc t u size
  let Z:=control t u.n
  have lo : 49≤Z:=a.lo
  let v := setI z 35 (z.index 35+3)
  have v35 : v.index 35=Z+3 := by rw [set_eq,ptr]
  have v3 : v.index (Z+3)=M := (set_ne _ _ (by omega)).trans
    ((fix _ (by omega) (by omega)).trans a.mask)
  have v4 : v.index (Z+4)=T := (set_ne _ _ (by omega)).trans
    ((fix _ (by omega) (by omega)).trans a.tmp)
  obtain ⟨w,e,a₀,w35,w46,w27,w12,w13,w14,w15⟩:=lookRun sc u lo v35 v3 v4
  have keep (k : Nat) (h : k<11 ∨ k=22 ∨ 49≤k) : w.index k=x.index k :=
    (a₀.keep k h).trans ((set_ne _ _ (by omega)).trans (fix _ (by omega) (by omega)))
  obtain ⟨y,p,b,s₀,l⟩:=endRun sc u lo w35 ((keep _ (by omega)).trans a.bound)
    w46 w27 w12 w13 w14 w15 ((keep _ (by decide)).trans size) hn
  refine ⟨y,(((r.seq (manyRun sc u z 35 3)).seq e).seq p).mono ?_,
    fun k g=>(b.keep k g).trans (keep k g),b.field.trans (a₀.field.trans f.field),
    b.val.trans (a₀.val.trans f.val),b.res.trans (a₀.res.trans f.res),s₀,l⟩
  rw [PortGauge.Reroll.seekFee];omega

theorem initRun (sc : Scalars P) (t : Table) (u : Input F P)
    (a : Header (control t u.n) T M n x) (size : x.index 1=physical u.n)
    (hn : n≤physical u.n) (raw : Raw (physical u.n) T n w x) :
    ∃ y,Runs sc u (init t) x y (fee (physical u.n)) ∧ Region T (physical u.n) x y ∧
      Target (physical u.n) M T n w y := by
  obtain ⟨v,r,keep,f,p,o,g,d⟩:=prepareRun sc t u a size hn
  have low:=raw.lo
  have b : Raw (physical u.n) T n w v := raw.keep (fun _ l _=>keep _ (by omega))
  obtain ⟨y,z,b',h⟩:=compileRun sc u b g d ((keep _ (by decide)).trans size)
  exact ⟨y,r.seq z,⟨fun k l m=>(b'.keep k l m).trans (keep k l),
    b'.field.trans f,b'.val.trans p,b'.res.trans o⟩,h⟩

#print axioms initRun
end Masks
end PortTwin
