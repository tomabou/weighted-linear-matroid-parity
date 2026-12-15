import WordFieldDonorLoopStep

/-! Iterate the same native loop over the physical opposite-axis deck.
Its return is the first genuine donor; the total charged instructions
are proportional to the number of inspected deck entries. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortGauge.Seek (Query Window scan charge Fixed)
open PortClip (Live)
open FiveBound (width)
open PortBill (physical)
set_option maxRecDepth 8400
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {b f n yes stop m k : Nat} {x : Ctrl F P}
  {S : FiveStore.Store F} {is : List Nat} {q : Query P} {r d a : Nat→Nat}

def resultPC (yes stop : Nat) (o : Option Nat) := if o.isSome then yes else stop

theorem loopNative (t : TensorBlocks.Table) (C : Codec F f) (sc : Scalars P) (H : File b)
    (weights : Ix b→Word b) (front back : List Native.Code)
    (live : Live t u S x) (raw : RawReady u q x is) (labels : Labels x d a (x.index 30) is)
    (pre : Start (loopCode t front yes stop back) u (jump x front.length) n)
    (candidateRoom : candidate t front stop≤n) (fu : (deck front stop).length≤n)
    (ends : yes≤n ∧ stop≤n) (labelAtTip : x.index 25=k) (hp : q.pivot<physical u.n) (hk : k<m)
    (range : ∀i∈is,i<physical u.n ∧ d i<m)
    (rank : WordRAM.GaugeRelocated.Ranks H.main m r) (plane : atReg H.env .seen 22)
    (neg : atReg H.env .scale (-1))
    (same : ∀i∈is,q.mask i=true → (r (d i)=r k ↔ q.target=q.score i))
    (space : Small b (n+is.length*itemFee t u.n)) (base : Small b 36) :
    let pick := is.find? (q.hit S)
    ∃ y Y j, Run C ⟨image b C u,weights⟩ (loopCode t front yes stop back)
      (state C H (jump x front.length)) (.step (state C Y (jump y (resultPC yes stop pick)))) j ∧
      j≤1+is.length*itemFee t u.n ∧ Window x y ∧ (∀i,pick=some i→Observed q S i y ∧ y.index 32=d i ∧ y.index 33=a i) ∧
      Y.main=H.main ∧ Y.aux=H.aux ∧ atReg Y.env .scale (-1) ∧ atReg Y.env .seen 22 ∧ (∀r,r≠.outer→r≠.inner→Y.env r=H.env r) ∧
      Start (loopCode t front yes stop back) u
        (jump y (resultPC yes stop pick)) (n+is.length*itemFee t u.n) := by
  induction is generalizing x H n with
  | nil =>
    have e:=enter (yes:=yes) (stop:=stop) t C H weights front back raw pre (space.down (by omega)) base
    have t' : Start (loopCode t front yes stop back) u (jump x stop) n :=
      ⟨⟨ends.2,pre.moves.2⟩,pre.prog,pre.rows,pre.pairs,pre.columns⟩
    refine ⟨x,H,1,.one e,by simp,Window.refl _,?_,rfl,rfl,neg,plane,fun _ _ _=>rfl,by simpa [resultPC] using t'⟩
    intro i h
    cases h
  | cons i is ih =>
    have delta : n+itemFee t u.n≤n+(i::is).length*itemFee t u.n := by
      rw [List.length_cons,Nat.add_mul]
      omega
    obtain ⟨hi,hd⟩:=range _ List.mem_cons_self
    obtain ⟨y,Y,j,first,bill,w,now,labs,obs,refD,refA,main,aux,scale,cls,envKeep,start⟩:=
      oneDonor t C sc H weights front back live raw labels pre candidateRoom fu ends labelAtTip
        hi hp hk hd rank plane neg (same _ List.mem_cons_self) (space.down delta) base
    have size : n+charge t (width u.n)≤n+(i::is).length*itemFee t u.n := by
      exact Nat.le_trans (by unfold itemFee;omega) delta
    by_cases hit:q.hit S i=true
    · have e : (i::is).find? (q.hit S)=some i := by simp [hit]
      have p : resultPC yes stop ((i::is).find? (q.hit S)) = yes := by rw [e];rfl
      rw [ite_eq_left hit] at first start
      refine ⟨y,Y,j,by simpa only [p] using first,by omega,w,?_,main,aux,scale,cls,envKeep,?_⟩
      · intro l h
        change (i::is).find? (q.hit S)=some l at h
        rw [e] at h
        have z:=Option.some.inj h
        exact z ▸ ⟨obs,refD,refA⟩
      have le (z : Nat) (hz : z≤n+charge t (width u.n)) := Nat.le_trans hz size
      rw [p]
      exact ⟨⟨le _ start.moves.1,fun k=>le _ (start.moves.2 k)⟩,
        le _ start.prog,le _ start.rows,le _ start.pairs,le _ start.columns⟩
    · rw [ite_eq_right hit] at first start
      have e : (i::is).find? (q.hit S)=is.find? (q.hit S) := by simp [hit]
      let n':=n+charge t (width u.n)
      have room : n'+is.length*itemFee t u.n≤n+(i::is).length*itemFee t u.n := by
        unfold n' itemFee
        rw [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega
      have label : y.index 25=k :=
        (w.keep 25 (by unfold Fixed;omega)).trans labelAtTip
      have rank' : WordRAM.GaugeRelocated.Ranks Y.main m r := main.symm ▸ rank
      obtain ⟨z,Z,j',tail,fee,frame,found,b₀,b₁,b₂,b₃,envTail,out⟩ :=
        ih Y (x:=y) (n:=n') (w.returned live).buffer now labs start
          (Nat.le_trans candidateRoom (Nat.le_add_right ..)) (Nat.le_trans fu (Nat.le_add_right ..))
          ⟨Nat.le_trans ends.1 (Nat.le_add_right ..),Nat.le_trans ends.2 (Nat.le_add_right ..)⟩
          label (fun l h=>range l (.tail _ h)) rank' cls scale
          (fun l h=>same l (.tail _ h)) (space.down room)
      have fullBill : j+j'≤1+(i::is).length*itemFee t u.n := by
        rw [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega
      refine ⟨z,Z,j+j',by simpa only [e] using first.append tail,fullBill,w.trans frame,
        ?_,b₀.trans main,b₁.trans aux,b₂,b₃,fun reg a b=>(envTail reg a b).trans (envKeep reg a b),?_⟩
      · simpa only [e] using found
      have le (z : Nat) (hz:z≤n'+is.length*itemFee t u.n) := Nat.le_trans hz room
      rw [e]
      exact ⟨⟨le _ out.moves.1,fun k=>le _ (out.moves.2 k)⟩,
        le _ out.prog,le _ out.rows,le _ out.pairs,le _ out.columns⟩

#print axioms loopNative
end WordRAM.FieldCPU.DonorScan
