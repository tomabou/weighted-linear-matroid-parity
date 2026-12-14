import PortMaskLocate
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Address compiler on a common, immutable link bank. Memory disjointness
is explicit; in particular the original visit length in ix22 survives. -/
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

structure Region (T N : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀ k,(k<11 ∨ k=22 ∨ 49≤k) → k<T ∨ T+N≤k → y.index k=x.index k
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Region.refl (x : Ctrl F P) : Region T N x x :=
  ⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩

theorem Raw.keep (a : Raw N T n w x) (pres : ∀k,T+N≤k → k<T+2*N → y.index k=x.index k) :
    Raw N T n w y := by
  refine ⟨a.lo,?_,a.room,a.even⟩
  intro j hj
  obtain ⟨r,c⟩:=a.pair _ hj
  exact ⟨(pres _ (by omega) (by omega)).trans r,(pres _ (by omega) (by omega)).trans c⟩

structure Target (N M T n : Nat) (w : Books P) (x : Ctrl F P) : Prop where
  lo : 49≤T
  room : ∀i<N,w.copied n i<N
  data : ∀i<N,x.index (T+i)=M+w.copied n i

theorem Target.keep (a : Target N M T n w x) (pres : ∀k,T≤k → k<T+N → y.index k=x.index k) :
    Target N M T n w y :=
  ⟨a.lo,a.room,fun i hi=>(pres _ (by omega) (by omega)).trans (a.data i hi)⟩

structure MapState (N M T n : Nat) (w : Books P) (x y : Ctrl F P) (i : Nat) : Prop where
  frame : Region T N x y
  position : Origin N M T n i y
  out : y.index 46=T+i
  data : ∀j<i,y.index (T+j)=M+w.copied n j

def issue := block [.save 46 17,.inc 46,.inc 12,.inc 14]
def compile := loop (.le 1 14) (locate ;;ₚ issue)
def compileFee (N : Nat) := N*(N*4+14)+1

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

theorem issueRun (sc : Scalars P) (u : Input F P) (a : Raw N T n w x)
    (q : MapState N M T n w x y i) (h : i<N) :
    ∃ z,Runs sc u (locate ;;ₚ issue) y z (N*4+12) ∧ MapState N M T n w x z (i+1) := by
  have lo:=a.lo
  have e : Raw N T n w y := a.keep (fun k l _=>q.frame.keep k (by omega) (by omega))
  obtain ⟨m,p,f,r,next,addr⟩ := locateRun sc u e q.position h
  have out:= (f.same 46 (by decide)).trans q.out
  have right := (r 12 (by decide) (by decide) (by decide) (by decide)).trans q.position.dst
  have tick := (r 14 (by decide) (by decide) (by decide) (by decide)).trans q.position.idx
  have head := (r 15 (by decide) (by decide) (by decide) (by decide)).trans q.position.first
  have mask := (f.same 27 (by decide)).trans q.position.mask
  let z:=after sc m [.save 46 17,.inc 46,.inc 12,.inc 14]
  have run : Runs sc u issue m z 4 := straight sc u m _
  have same (k : Nat) (side : k<11 ∨ k=22 ∨ 49≤k) (ne : k≠T+i) : z.index k=y.index k := by
    simp only [z,after,act,out]
    repeat rw [set_ne _ _ (by omega)]
    exact f.same _ (by omega)
  refine ⟨z,p.seq run,⟨?_,f.field.trans q.frame.field,f.val.trans q.frame.val,
    f.res.trans q.frame.res⟩,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact fun k s g=>(same k s (by omega)).trans (q.frame.keep k s g)
  · simp [z,after,act,setI,put,out,next,show 13≠T+i by omega]
  · simp [z,after,act,setI,put,out,right,show 12≠T+i by omega];omega
  · simp [z,after,act,setI,put,out,tick,show 14≠T+i by omega]
  · simp [z,after,act,setI,put,out,head,show 15≠T+i by omega]
  · simp [z,after,act,setI,put,out,mask,show 27≠T+i by omega]
  · simp [z,after,act,setI,put,out,show 46≠T+i by omega];omega
  intro j hj
  by_cases eq : j=i
  · subst j
    simp [z,after,act,setI,put,out,addr,show T+i≠14 by omega,show T+i≠12 by omega,show T+i≠46 by omega]
  exact (same _ (by omega) (by omega)).trans (q.data _ (by omega))

theorem compileRun (sc : Scalars P) (u : Input F P) (a : Raw N T n w x)
    (q : Origin N M T n 0 x) (dst : x.index 46=T) (dim : x.index 1=N) :
    ∃ y,Runs sc u compile x y (compileFee N) ∧ Region T N x y ∧ Target N M T n w y := by
  have lo:=a.lo
  have size {y : Ctrl F P} {i : Nat} (p : MapState N M T n w x y i) : y.index 1=N :=
    (p.frame.keep 1 (by decide) (by omega)).trans dim
  have init : MapState N M T n w x x 0 := ⟨.refl _,q,dst,fun _ h=>False.elim (by omega)⟩
  obtain ⟨y,p,f⟩ := iterate (n:=N) (k:=N*4+12) (d:=.le 1 14) (body:=locate ;;ₚ issue)
    (fun i y=>MapState N M T n w x y i) init
    (fun i j _ q=>⟨by rw [test,size q,q.position.idx];omega,issueRun sc u a q j⟩)
    (fun y stop=>by rw [test,size stop,stop.position.idx];omega)
  refine ⟨y,p,f.frame,lo,?_,f.data⟩
  intro i hi
  by_cases lt : i/2<n
  · rw [w.here _ lt];exact hi
  exact (a.cell hi (by omega)).2

#print axioms compileRun
end Masks
end PortTwin
