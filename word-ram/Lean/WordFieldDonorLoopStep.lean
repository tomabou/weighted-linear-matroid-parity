import WordFieldDonorLoopImage

/-! One body iteration including the loop's bounds check and price
class decision. The same image exits on a hit or returns to the exact
same head on a miss. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortGauge.Seek (Query Window scan charge Fixed)
open PortClip (Live)
open FiveBound (width)
open PortBill (physical)
open WordBootAuxCPU (atPC leAt)

set_option maxRecDepth 8300
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false

def itemFee (t : TensorBlocks.Table) (n : Nat) := charge t (width n)+37

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {b f n i yes stop m k : Nat} {x : Ctrl F P}
  {S : FiveStore.Store F} {is : List Nat} {q : Query P} {r d a : Nat→Nat}

theorem stateIndex (C : Codec F f) {x : Ctrl F P} {j : Nat}
    (slotFit : Small b j) (fit : Small b (x.index j)) :
    labelAt (lower b C x) (.reg j)=x.index j := by
  simp only [labelAt,socket,lower,idx_eq slotFit,idx_eq fit]

theorem stateJump (C : Codec F f) (H : File b) (x : Ctrl F P) (p : Nat) :
    state C H (jump x p)=atPC (lower b C x) H p := rfl

theorem enter (t : TensorBlocks.Table) (C : Codec F f) (H : File b) (weights : Ix b→Word b)
    (front back : List Native.Code)
    (raw : RawReady u q x is)
    (pre : Start (loopCode t front yes stop back) u (jump x front.length) n)
    (larger : Small b n) (base : Small b 36) :
    Tick C ⟨image b C u,weights⟩ (loopCode t front yes stop back)
      (state C H (jump x front.length))
      (.step (state C H (jump x (if is=[] then stop else (deck front stop).length)))) 1 := by
  let σ:=lower b C x
  have sz : Small b front.length := larger.down pre.moves.1
  have a : labelAt σ (.reg 36)=x.index 36 := stateIndex C base (larger.down (pre.moves.2 36))
  have c : labelAt σ (.reg 30)=x.index 30 := stateIndex C (base.down (by decide)) (larger.down (pre.moves.2 30))
  have e := leAt (C:=C) (I:=⟨image b C u,weights⟩) (σ:=σ) (H:=H) sz (entryPlaced t front yes stop back)
  rw [a,c] at e
  have cond : x.index 36≤x.index 30 ↔ is=[] := by
    rw [raw.stop]
    cases is <;> simp <;> omega
  rw [←show (deck front stop).length=front.length+1 by simp [deck,entry]] at e
  rw [stateJump,stateJump]
  simpa only [cond,σ] using e

theorem oneDonor (t : TensorBlocks.Table) (C : Codec F f) (sc : Scalars P) (H : File b)
    (weights : Ix b→Word b) (front back : List Native.Code)
    (live : Live t u S x) (raw : RawReady u q x (i::is)) (labels : Labels x d a (x.index 30) (i::is))
    (pre : Start (loopCode t front yes stop back) u (jump x front.length) n)
    (candidateRoom : candidate t front stop≤n) (fu : (deck front stop).length≤n)
    (ends : yes≤n ∧ stop≤n) (labelAtTip : x.index 25=k)
    (hi : i<physical u.n) (hp : q.pivot<physical u.n)
    (hk : k<m) (hd : d i<m)
    (rank : WordRAM.GaugeRelocated.Ranks H.main m r) (plane : atReg H.env .seen 22)
    (neg : atReg H.env .scale (-1))
    (same : q.mask i=true → (r (d i)=r k ↔ q.target=q.score i))
    (space : Small b (n+itemFee t u.n)) (base : Small b 36) :
    ∃ y Y j,Run C ⟨image b C u,weights⟩ (loopCode t front yes stop back)
      (state C H (jump x front.length))
      (.step (state C Y (jump y (if q.hit S i then yes else front.length)))) j ∧
      j≤itemFee t u.n ∧ Window x y ∧ RawReady u q y is ∧ Labels y d a (y.index 30) is ∧
      Observed q S i y ∧ y.index 32=d i ∧ y.index 33=a i ∧ Y.main=H.main ∧ Y.aux=H.aux ∧ atReg Y.env .scale (-1) ∧ atReg Y.env .seen 22 ∧ (∀r,r≠.outer→r≠.inner→Y.env r=H.env r) ∧
      Start (loopCode t front yes stop back) u
        (jump y (if q.hit S i then yes else front.length)) (n+charge t (width u.n)) := by
  let p:=candidate t front stop
  let f₀:=deck front stop
  let β:=DonorClass.decideCode p yes front.length++back
  let pr:=loopCode t front yes stop back
  let I : InputROM b f := ⟨image b C u,weights⟩
  have room : Small b (n+charge t (width u.n)) := space.down (by unfold itemFee;omega)
  have e := enter (yes:=yes) (stop:=stop) t C H weights front back raw pre (space.down (by omega)) base
  simp only [List.cons_ne_nil,ite_false] at e
  have pre' : Start (ChartNative.code (scan t) f₀ p β) u (jump x f₀.length) n :=
    ⟨⟨fu,pre.moves.2⟩,pre.prog,pre.rows,pre.pairs,pre.columns⟩
  obtain ⟨y,j,read,bill,w,ready,tail,observed,L,R,flow⟩ := nativeRefs (ret:=p) t C sc H weights
    f₀ β live raw d a labels hi hp pre' candidateRoom room
  let τ := lower b C y
  have word (j : Nat) (le:j≤36) : labelAt τ (.reg j)=y.index j :=
    stateIndex C (base.down le) (room.down (flow.moves.2 j))
  have donor : labelAt τ (.reg 32)=d i := (word 32 (by decide)).trans L
  have tip : labelAt τ (.reg 25)=k :=
    (word 25 (by decide)).trans ((w.keep 25 (by unfold Fixed;omega)).trans labelAtTip)
  have mask : labelAt τ (.reg 31)≠labelAt τ (.reg 28) ↔ q.mask i=true := by
    rw [word 31 (by decide),word 28 (by decide),observed.bit,observed.orient,q.invert]
  have probe : DonorGuard.value C τ=q.probe S i := by
    change C.dec (C.enc (y.field (idx b 1).val))=_
    rw [C.ok,idx_eq (base.down (show 1≤36 by decide))]
    exact observed.value
  have fit : Small b (p+8) := space.down (by unfold itemFee;omega)
  obtain ⟨Y,k',decideRun,fee,main,aux,scale,cls,envKeep⟩ := DonorClass.decideNative
    (C:=C) (I:=I) (σ:=τ) (H:=H) (exactCandidate t front yes stop back)
    fit (base.down (by decide)) neg plane rank donor tip hd hk mask probe same
  have e' : Run C I pr (state C H (jump x front.length)) (.step (state C H (jump y p))) (1+j) :=
    .more e read
  have pc : (if q.hit S i then yes else front.length)≤n+charge t (width u.n) := by
    split
    · have h:=ends.1;omega
    have h:=pre.moves.1
    change front.length≤n at h
    omega
  exact ⟨y,Y,1+j+k',e'.append decideRun,by unfold itemFee;omega,w,ready,tail,observed,L,R,main,aux,scale,cls,envKeep,
    ⟨⟨pc,flow.moves.2⟩,flow.prog,flow.rows,flow.pairs,flow.columns⟩⟩

#print axioms enter
#print axioms oneDonor
end WordRAM.FieldCPU.DonorScan
