import WordClockStrip
namespace WordRAM.FieldCPU.Repair.Reseat.Strip
open Ordinary Native ParityCode ParityMachine Native.Probe WordAudit.Clock
open WordAudit.Clock.Merge (value inside)
open Cycle (loc)
set_option maxHeartbeats 800000
set_option maxRecDepth 2500
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc p q stop start line alias d h c m g i k j :Nat}
    {C:Codec F f} {I:InputROM b f} {prog pre: List Code} {σ τ υ:State b f} {H:File b} 
    {xs:List Nat} {names labels color J:Nat→Nat}

structure Same (σ τ:State b f):Prop where
  regs:∀i,Small b i→i≠13→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem skip (L:Lines b pc (code pc stop) prog) (pos:σ.pc.val=pc+7)
    (lp:23<q) (r:index σ 22=q) (mark:index σ 13=q) (block:index σ 12=c):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤6 ∧ τ.pc.val=pc+14 ∧ Same σ τ ∧
      index τ 13=if q<index σ 23 ∧ index σ q=c then index σ (q+1) else q:=by
  have cap:Small b (pc+25):=L.cap
  have exit:(go σ (pc+14)).pc.val=pc+14:=idx_eq (cap.down (by omega))
  have unchanged:Same σ (go σ (pc+14)):=⟨fun _ _ _=>rfl,rfl,rfl⟩
  have t7:WordRAM.Native.Tick C I prog ⟨σ,H⟩
    (.step ⟨if index σ 23≤q then go σ (pc+14) else next σ,H⟩) 1:=by
    apply L.issue (i:=7) (op:=.le (.reg 23) (.reg 22) (pc+14)) (show 7<25 by decide) pos rfl
    change Next.step (if index σ 23≤index σ 22 then _ else _)=_
    rw [r]
  by_cases last:index σ 23≤q
  · rw [ite_eq_left last] at t7
    exact ⟨_,_,.one t7,by decide,exit,unchanged,by rw [ite_eq_right (by omega:¬(q<index σ 23 ∧ index σ q=c))];exact mark⟩
  rw [ite_eq_right last] at t7
  let a:=next σ
  have p8:a.pc.val=pc+8:=nextpc pos (cap.down (by omega))
  have t8:WordRAM.Native.Tick C I prog ⟨a,H⟩
    (.step ⟨if index σ q≤c then go σ (pc+10) else next a,H⟩) 1:=by
    apply L.issue (i:=8) (op:=.le (.ptr 22) (.reg 12) (pc+10)) (show 8<25 by decide) p8 rfl
    change Next.step (if labelAt σ (.ptr 22)≤index σ 12 then go a _ else _)=_
    rw [Merge.value,r,block];rfl
  by_cases low:index σ q≤c
  · rw [ite_eq_left low] at t8
    let z:=go σ (pc+10)
    have p10:z.pc.val=pc+10:=idx_eq (cap.down (by omega))
    have t10:WordRAM.Native.Tick C I prog ⟨z,H⟩
      (.step ⟨if c≤index σ q then go σ (pc+12) else next z,H⟩) 1:=by
      apply L.issue (i:=10) (op:=.le (.reg 12) (.ptr 22) (pc+12)) (show 10<25 by decide) p10 rfl
      change Next.step (if index σ 12≤labelAt σ (.ptr 22) then go z _ else _)=_
      rw [Merge.value,r,block];rfl
    by_cases high:c≤index σ q
    · rw [ite_eq_left high] at t10
      let s:=go σ (pc+12)
      let t:=Probe.set s 13 (q+1)
      let u:=Probe.set t 13 (index σ (q+1))
      have p12:s.pc.val=pc+12:=idx_eq (cap.down (by omega))
      have p13:t.pc.val=pc+13:=setpc p12 (cap.down (by omega))
      have p14:u.pc.val=pc+14:=setpc p13 (cap.down (by omega))
      have sm:Small b (q+1):=(inside σ 23).down (by omega)
      have h:index t 13=q+1:=set_ok sm
      have stay:index t (q+1)=index σ (q+1):=set_index sm (sm.down (by omega)) (by omega)
      have t12:dispatch C I.data s (.inc (.reg 13) (.reg 22))=.step t:=by
        change Next.step (Probe.set s 13 (index σ 22+1))=_
        rw [r]
      have t13:dispatch C I.data t (.mov (.reg 13) (.ptr 13))=.step u:=by
        change Next.step (Probe.set t 13 (labelAt t (.ptr 13)))=_
        rw [Merge.value,h,stay]
      have run:Run C I prog ⟨σ,H⟩ (.step ⟨u,H⟩) 5:=.more t7 (.more t8 (.more t10
        (.more (L.issue (i:=12) (show 12<25 by decide) p12 rfl t12)
          (.one (L.issue (i:=13) (show 13<25 by decide) p13 rfl t13)))))
      refine ⟨u,_,run,by decide,p14,⟨?_,rfl,rfl⟩,?_⟩
      · intro i smi ne
        have e:index u i=index t i:=set_index smi (sm.down (by omega)) ne
        exact e.trans (set_index smi (sm.down (by omega)) ne)
      · rw [ite_eq_left (by omega:q<index σ 23 ∧ index σ q=c)]
        exact set_ok (inside σ _)
    rw [ite_eq_right high] at t10
    have p11:(next z).pc.val=pc+11:=nextpc p10 (cap.down (by omega))
    refine ⟨_,4,.more t7 (.more t8 (.more t10 (.one (L.issue (i:=11) (op:=.jump (pc+14))
      (show 11<25 by decide) p11 rfl rfl)))),by decide,exit,unchanged,?_⟩
    rw [ite_eq_right (by omega:¬(q<index σ 23 ∧ index σ q=c))];exact mark
  rw [ite_eq_right low] at t8
  have p9:(next a).pc.val=pc+9:=nextpc p8 (cap.down (by omega))
  refine ⟨_,3,.more t7 (.more t8 (.one (L.issue (i:=9) (op:=.jump (pc+14))
    (show 9<25 by decide) p9 rfl rfl))),by decide,exit,unchanged,?_⟩
  rw [ite_eq_right (by omega:¬(q<index σ 23 ∧ index σ q=c))];exact mark

#print axioms skip
end WordRAM.FieldCPU.Repair.Reseat.Strip
