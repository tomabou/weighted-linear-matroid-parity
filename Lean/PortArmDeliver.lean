import PortArmBundle
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Recover the retirement payload from the reserved band after the
normal insertion, which may itself have reset the dense chart. The only
extra mutable words below this band are the two exchange cursors. -/
namespace PortArm
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Replay (Untouched jumped hop hopRun)
open StencilPort (header)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanArena (mark dynamic Stays Arena)
set_option maxHeartbeats 920000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {u : Input F P} {tab : Table}
  {N A B T L D t b i j p q k R : Nat} {f : Nat→Nat} {g : Nat→Bool}

open PortChart.Exit.Sweeper.Evict (roster pick pairs)
open PortRoster.Stem (encode)
namespace Donor
variable {tag : Nat→Option Nat} {keys ds : List Nat} {seat : Option Nat} {a d : Nat}

open StencilStartup (directory)
open StencilPivotQueue (Queue)
open StencilPivotCursor (key)
open PortFreshBank (Space)
open FiveStore (Store)
open FiveBound (width)
variable {s : Store F}

structure Installed (tab : Table) (N D : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀ i,i<10 ∨ (21<i ∧ i≠27)→i<key D N ∨ key D N+2≤i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

def seedQueue : List Atom := [.get 14 12,.inc 12,.save 13 12,.inc 13,.save 13 14]
def locateQueue (tab : Table) :=
  block [.mov 13 (header tab+5)] ;;ₚ hop 13 1 10 ;;ₚ hop 12 1 9
def activate (tab : Table) := address tab ;;ₚ locateQueue tab ;;ₚ block seedQueue

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem locateQueueRun (sc : Scalars P) (u : Input F P)
    (atT : x.index 12=T) (dim : x.index 1=N) (right : D=x.index (header tab+5)+N) :
    ∃ y, Runs sc u (locateQueue tab) x y (25*N+5) ∧ Untouched x y 10 21 ∧
      y.index 13=key D N ∧ y.index 12=head T N := by
  let v := setI x 13 (x.index (header tab+5))
  let w := jumped v 13 10 N
  let y := jumped w 12 9 N
  have p : Runs sc u (block [.mov 13 (header tab+5)]) x v 1 := straight sc u x _
  have h := hopRun sc u v 13 1 10 (by decide) (by decide) (by decide)
  have g := hopRun sc u w 12 1 9 (by decide) (by decide) (by decide)
  rw [show v.index 1=N from dim] at h
  rw [show w.index 1=N from dim] at g
  refine ⟨y,(p.seq (h.seq g)).mono (by omega),⟨?_,rfl,rfl,rfl⟩,?_,?_⟩
  · intro i r
    simp [y,w,v,jumped,setI,put,show i≠13 by omega,show i≠12 by omega,show i≠11 by omega]
  · change x.index (header tab+5)+N*10=_
    unfold StencilPivotCursor.key;omega
  change x.index 12+N*9=_
  unfold head;omega

theorem seedQueueRun (sc : Scalars P) (u : Input F P)
    (lo : 37≤key D N) (sep : key D N+2≤head T N) (fit : last T N≤x.index (header tab+1))
    (reg : header tab+1<key D N) (high : 49≤header tab)
    (ptr : x.index 13=key D N) (start : x.index 12=head T N)
    (payload : Parcel T N ds x) :
    ∃ y, Runs sc u (block seedQueue) x y 5 ∧ Installed tab N D x y ∧
      Queue tab N D (tape y) (pairs ds) := by
  let v := setI (setI x 14 (tailAt T N ds)) 12 (head T N+1)
  let b := setI v (key D N) (head T N+1)
  let w := setI b 13 (key D N+1)
  let y := setI w (key D N+1) (tailAt T N ds)
  have begin' : after sc x [.get 14 12,.inc 12]=v := by
    simp only [v,after,act,start,payload.ptr,set_ne _ _ (by decide : 12≠14)]
  have first : act sc v (.save 13 12)=b := by
    rw [act,show v.index 13=key D N from ptr];rfl
  have rise : act sc b (.inc 13)=w := by
    rw [act,show b.index 13=key D N from (set_ne _ _ (by omega)).trans ptr]
  have stop : act sc w (.save 13 14)=y := by
    rw [act,show w.index 14=tailAt T N ds from
      (set_ne _ _ (by decide)).trans ((set_ne _ _ (by omega)).trans rfl)];rfl
  have end' : after sc x seedQueue=y := by
    change after sc (after sc x [.get 14 12,.inc 12]) [.save 13 12,.inc 13,.save 13 14]=_
    rw [begin',after,first,after,rise,after,stop]
    rfl
  have m : Installed tab N D x y := by
    refine ⟨?_,rfl,rfl,rfl⟩
    intro i low away
    unfold y w b v
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),
      set_ne _ _ (by omega),set_ne _ _ (by omega)]
  have left : y.index (key D N)=head T N+1 := by
    unfold y w b
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
  have right : y.index (key D N+1)=tailAt T N ds := set_eq _ _ _
  refine ⟨y,by rw [←end'];exact straight sc u x _,m,?_,?_,?_,?_⟩
  · change key D N+2≤y.index _
    omega
  · change y.index _=y.index _+2*(pairs ds).length
    rw [left,right,pairs,List.length_map];rfl
  · change y.index _≤y.index _
    rw [right,m.keep _ (by omega) (by omega)]
    have := payload.fit
    unfold tailAt head last at *;omega
  change StencilPivotQueue.words (tape y) (y.index _) _
  rw [left]
  exact StencilPivotQueue.copy payload.data (fun _ a _=>m.keep _ (by omega) (by omega))

theorem activateRun (sc : Scalars P) (h : Space tab u x) (ar : Arena tab u R x)
    (buf : PortClip.Live tab u s x)
    (parcel : Parcel (mark u.n R) (physical u.n) ds x) :
    ∃ y, Runs sc u (activate tab) x y (449*physical u.n+76) ∧
      Installed tab (physical u.n) (directory tab u.n) x y ∧
      PortClip.Live tab u s y ∧
      Queue tab (physical u.n) (directory tab u.n) (tape y) (pairs ds) := by
  have high := StencilPivotWindow.ceiling tab
  have off : header tab+8≤key (directory tab u.n) (physical u.n) ∧
      key (directory tab u.n) (physical u.n)≤PortFreshBank.top tab u := by
    have e := PortScanArena.below tab u
    change header tab+8≤PortScanArena.key tab u.n ∧ _ 
    exact ⟨Nat.le_trans e.1 e.2.1,e.2.2.2⟩
  have first := ar.above
  have small := ar.safe
  have room := PortScanArena.location u.n R
  have hn : 0<physical u.n := Nat.lt_of_lt_of_le buf.live.positive buf.live.narrow
  have fits : last (mark u.n R) (physical u.n)≤x.index (header tab+1) := by
    unfold last;omega
  obtain ⟨v,e,f,st⟩ := addressRun sc h ar buf.live.factors.dim
  have d : directory tab u.n=v.index (header tab+5)+physical u.n := by
    rw [f.keep _ (by omega)];exact buf.ptr
  have ptr : v.index 12=mark u.n R := st.ptr
  obtain ⟨z,g,m,l,r⟩ := locateQueueRun sc u ptr st.dim d
  have stable (i : Nat) (hi : i<10 ∨ 21<i ∧ i≠27) : z.index i=x.index i :=
    (m.same _ (by omega)).trans (f.keep i hi)
  have saved := parcel.copy (y:=z) (fun _ lo _=>stable _ (by unfold head at lo;omega))
  obtain ⟨y,w,a,q⟩ := seedQueueRun sc u (by omega) (by unfold head;omega)
    (by rw [stable _ (by omega)];exact fits) (by omega) high l r saved
  have fixed : Installed tab (physical u.n) (directory tab u.n) x y :=
    ⟨fun i b c=>(a.keep i b c).trans (stable i b),a.field.trans (m.field.trans f.field),
      a.val.trans (m.val.trans f.val),a.res.trans (m.res.trans f.res)⟩
  refine ⟨y,(e.seq (g.seq w)).mono (by omega),fixed,?_,q⟩
  apply StencilPivotWindow.keep buf
  · intro i a
    change i<7 ∨ i=9 ∨ (header tab≤i ∧ i<key (directory tab u.n) (physical u.n)) ∨
      x.index (header tab+1)≤i at a
    exact fixed.keep _ (by omega) (by omega)
  exact fun _ _=>congrFun fixed.field _

#print axioms activateRun
#print axioms locateQueueRun
#print axioms seedQueueRun
end Donor
end PortArm
