import PortFreshAddress
import PortScanGrow
import PortScanFlush

/-! One reserved metadata tuple: start, end, allocation cursor. -/
namespace PortScanMeta
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Replay (Untouched hop jumped hopRun)
open PortBill (physical)
open PortFreshBank (top base cap Space before)
open StencilPort (header)
open StencilStartup (directory)
open StencilRelink (Buffer)
open TensorBlocks (Table)

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {x y z : Ctrl F P}
    {i j p n w N R : Nat}


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {s : FiveStore.Store F}


def locate (t : Table) :=
  (PortFreshBank.address t ;;ₚ PortFreshBank.setCap) ;;ₚ hop 10 15 1 ;;ₚ block [.inc 10]

def fee (N : Nat) := 120*N+36

theorem locateRun (sc : Scalars P) (h : Space t u x) :
    ∃ y, Runs sc u (locate t) x y (fee (physical u.n)) ∧
      Untouched x y 10 21 ∧ y.index 10=top t u := by
  obtain ⟨v,e,f,a,_,m,r⟩ := PortFreshBank.addressRun sc h
  obtain ⟨b,j,g,z,_,c⟩ := PortFreshBank.setCapRun sc h.even h.legal.2 m r
  have d := hopRun sc u b 10 15 1 (by decide) (by decide) (by decide)
  rw [c] at d
  let q := jumped b 10 1 (cap u)
  let y := setI q 10 (q.index 10+1)
  have cost : cap u≤12*physical u.n := by
    have hl := h.legal.2
    have hm := h.small
    rw [PortFreshBank.available u h.even]
    unfold physical
    omega
  refine ⟨y,((e.seq j).seq (d.seq (straight sc u q [.inc 10]))).mono ?_,⟨?_,
    g.field.trans f.field,g.val.trans f.val,g.res.trans f.res⟩,?_⟩
  · change _+(cap u*(1+3)+2+1)≤_
    unfold fee;omega
  · intro i hi
    unfold y q jumped
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),g.same i hi,f.same i hi]
  · unfold y q jumped
    rw [set_eq,set_ne _ _ (by decide),set_eq,z,a,Nat.mul_one]
    unfold top;omega

def fetch (t : Table) := locate t ;;ₚ block [.get 97 10]

theorem fetchRun (sc : Scalars P) (h : Space t u x) :
    ∃ y, Runs sc u (fetch t) x y (fee (physical u.n)+1) ∧
      Untouched x y 10 97 ∧ y.index 97=x.index (top t u) ∧
      ∀ j, 21<j → j≠97 → y.index j=x.index j := by
  obtain ⟨z,g,k,l⟩ := locateRun sc h
  refine ⟨setI z 97 (z.index (z.index 10)),g.seq (straight sc u z [.get 97 10]),
    ⟨fun i hi=>(set_ne _ _ (by omega)).trans (k.same _ (by omega)),k.field,k.val,k.res⟩,
    ?_,fun j hi n=>(set_ne _ _ n).trans (k.same _ (by omega))⟩
  have := before t u
  rw [set_eq,l,k.same _ (by unfold top;omega)]

def send : List Atom := [.save 10 17,.inc 10,.save 10 2,.inc 10,.save 10 17]
def cmd (t : Table) :=
  ((locate t ;;ₚ block [.mov 17 2]) ;;ₚ PortScanGrow.grow) ;;ₚ block send

def cost (N w : Nat) := fee N+1+PortScanGrow.fee N w+5

structure Saved (t : Table) (u : Input F P) (R bound : Nat) (x : Ctrl F P) : Prop where
  first : x.index (top t u)=R
  last : x.index (top t u+1)=bound
  cursor : x.index (top t u+2)=R

structure Launched (t : Table) (u : Input F P) (w : Nat) (x y : Ctrl F P) : Prop where
  saved : Saved t u (x.index 2) (y.index 2) y
  jump : y.index 2=x.index 2+PortScanGrow.capacity (physical u.n) w
  fixed : ∀ j, j≠2 → (j<10 ∨ 21<j) → (j<top t u ∨ top t u+3≤j) →
    y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem sendRun (sc : Scalars P) (x : Ctrl F P) (ptr : x.index 10=top t u) :
    ∃ y, Runs sc u (block send) x y 5 ∧ Saved t u (x.index 17) (x.index 2) y ∧
      (∀ j, j≠10 → (j<top t u ∨ top t u+3≤j) → y.index j=x.index j) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result := by
  have lo : 49≤top t u := by have := before t u;unfold top;omega
  let p := top t u
  let a := setI (setI x p (x.index 17)) 10 (p+1)
  let b := setI (setI a (p+1) (x.index 2)) 10 (p+2)
  let y := setI b (p+2) (x.index 17)
  have e : after sc x send=y := by
    change x.index 10=p at ptr
    change 49≤p at lo
    simp only [send,after,act,ptr,set_ne _ _ (show 10≠p by omega),
      set_ne _ _ (show 2≠10 by decide),set_ne _ _ (show 2≠p by omega),
      set_ne _ _ (show 17≠10 by decide),set_ne _ _ (show 17≠p by omega),
      set_ne _ _ (show 17≠p+1 by omega),set_ne _ _ (show 10≠p+1 by omega),set_eq]
    rfl
  have run := straight sc u x send
  rw [e] at run
  refine ⟨y,run,⟨?_,?_,?_⟩,?_,rfl,rfl,rfl⟩
  · unfold y b a p
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),
      set_ne _ _ (by omega),set_eq]
  · unfold y b p
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
  · exact set_eq _ _ _
  · intro i ne e
    unfold y b a p
    rw [set_ne _ _ (by omega),set_ne _ _ ne,set_ne _ _ (by omega),set_ne _ _ ne,
      set_ne _ _ (by omega)]

theorem run (sc : Scalars P) (h : Space t u x) (hn : x.index 1=physical u.n)
    (hw : x.index 5=w) :
    ∃ y, Runs sc u (cmd t) x y (cost (physical u.n) w) ∧ Launched t u w x y := by
  obtain ⟨a,p,f,e⟩ := locateRun sc h
  let b := setI a 17 (a.index 2)
  have keep (i : Nat) (hi : i<10 ∨ 21<i) : b.index i=x.index i :=
    (set_ne _ _ (by omega)).trans (f.same i hi)
  obtain ⟨c,g,d⟩ := PortScanGrow.run sc u (physical u.n) w b
    ((keep _ (by omega)).trans hn) ((keep _ (by omega)).trans hw)
  have entry : c.index 10=top t u := by
    rw [d.fixed _ (by omega) (by omega)];exact e
  obtain ⟨y,j,m,r,U,V,W⟩ := sendRun sc c entry
  have st : c.index 17=x.index 2 := by
    rw [d.fixed _ (by omega) (by omega)]
    unfold b;rw [set_eq,f.same _ (by omega)]
  have lim : y.index 2=c.index 2 := by
    have := before t u
    exact r _ (by decide) (by unfold top;omega)
  rw [st] at m
  refine ⟨y,((p.seq (straight sc u a [.mov 17 2])).seq g).seq j,?_,?_,?_,
    U.trans (d.field.trans f.field),V.trans (d.val.trans f.val),W.trans (d.res.trans f.res)⟩
  · rw [lim];exact m
  · rw [lim,d.total,keep _ (by omega)]
  · intro i ne lo hi
    rw [r i (by omega) hi,d.fixed i ne (by omega),keep i lo]

#print axioms fetchRun
#print axioms run
end PortScanMeta

