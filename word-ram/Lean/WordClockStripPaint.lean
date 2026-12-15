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

theorem suffix (L:Lines b pc (code pc stop) prog):
    Lines b (pc+18) (Burst.code 19 pc [.reg 12,.reg 13,.reg 10]) prog:=by
  have h:Small b (pc+25):=L.cap
  refine ⟨h,?_⟩
  intro i hi
  rw [show pc+18+i=pc+(i+18) by omega,L.line (i+18) (by change i<7 at hi;change i+18<25;omega)]
  rfl

structure Set (σ τ:State b f) (q d c j:Nat): Prop where
  keep:∀i,Small b i→i≠19→i≠22→(i<q ∨ q+3≤i)→index τ i=index σ i
  pos:index τ 22=q
  color:index τ q=c
  jump:index τ (q+1)=j
  name:index τ (q+2)=d
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem paint (L:Lines b pc (code pc stop) prog) (pos:σ.pc.val=pc+14) (lo:23<q)
    (r:index σ 22=q+3) (name:index σ 10=d) (color:index σ 12=c) (jump:index σ 13=j):
    ∃τ,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 11 ∧ τ.pc.val=pc ∧ Set σ τ q d c j:=by
  have cap:Small b (pc+25):=L.cap
  have sm:Small b (q+3):=r ▸ inside σ 22
  let s1:=Probe.set σ 22 (q+2)
  let s2:=Probe.set s1 22 (q+1)
  let s3:=Probe.set s2 22 q
  let s4:=Probe.set s3 19 q
  have p1:s1.pc.val=pc+15:=setpc pos (cap.down (by omega))
  have p2:s2.pc.val=pc+16:=setpc p1 (cap.down (by omega))
  have p3:s3.pc.val=pc+17:=setpc p2 (cap.down (by omega))
  have p4:s4.pc.val=pc+18:=setpc p3 (cap.down (by omega))
  have r1:index s1 22=q+2:=set_ok (sm.down (by omega))
  have r2:index s2 22=q+1:=set_ok (sm.down (by omega))
  have r3:index s3 22=q:=set_ok (sm.down (by omega))
  have r4:index s4 19=q:=set_ok (sm.down (by omega))
  have stay (i:Nat) (fit:Small b i) (n:i≠22) (m:i≠19):index s4 i=index σ i:=by
    have a:index s1 i=index σ i:=set_index fit (sm.down (by omega)) n
    have b:index s2 i=index s1 i:=set_index fit (sm.down (by omega)) n
    have e:index s3 i=index s2 i:=set_index fit (sm.down (by omega)) n
    have d:index s4 i=index s3 i:=set_index fit (sm.down (by omega)) m
    rw [d,e,b,a]
  have t1:dispatch C I.data σ (.dec (.reg 22) (.reg 22))=.step s1:=by
    change Next.step (Probe.set σ 22 (index σ 22-1))=_
    rw [r];rfl
  have t2:dispatch C I.data s1 (.dec (.reg 22) (.reg 22))=.step s2:=by
    change Next.step (Probe.set s1 22 (index s1 22-1))=_
    rw [r1];rfl
  have t3:dispatch C I.data s2 (.dec (.reg 22) (.reg 22))=.step s3:=by
    change Next.step (Probe.set s2 22 (index s2 22-1))=_
    rw [r2];rfl
  have t4:dispatch C I.data s3 (.mov (.reg 19) (.reg 22))=.step s4:=by
    change Next.step (Probe.set s3 19 (index s3 22))=_
    rw [r3]
  have path:Run C I prog ⟨σ,H⟩ (.step ⟨s4,H⟩) 4:=
    .more (L.issue (i:=14) (show 14<25 by decide) pos rfl t1)
    (.more (L.issue (i:=15) (show 15<25 by decide) p1 rfl t2)
    (.more (L.issue (i:=16) (show 16<25 by decide) p2 rfl t3)
      (.one (L.issue (i:=17) (show 17<25 by decide) p3 rfl t4))))
  have free:∀a∈([.reg 12,.reg 13,.reg 10]:List Adr),Burst.free s4 19 (q+3) a:=by
    simp [Burst.free]
  obtain ⟨τ,exe,last,w⟩:=Burst.script (C:=C) (I:=I) (H:=H) (suffix L) p4
    (cap.down (by omega)) r4 (by omega) sm free
  have eq:([.reg 12,.reg 13,.reg 10]:List Adr).map (Burst.val s4)=[c,j,d]:=by
    simp only [List.map_cons,List.map_nil,Burst.val]
    rw [stay 12 (sm.down (by omega)) (by decide) (by decide),color,
      stay 13 (sm.down (by omega)) (by decide) (by decide),jump,
      stay 10 (sm.down (by omega)) (by decide) (by decide),name]
  rw [eq] at w
  have a:index s4 22=q:=(set_index (sm.down (by omega)) (sm.down (by omega)) (by decide : 22≠19)).trans r3
  exact ⟨τ,path.append exe,last,⟨fun i h m n s=>(w.keep _ h m s).trans (stay i h n m),
    (w.keep _ (sm.down (by omega)) (by decide) (.inl (by omega))).trans a,w.words 0 _ rfl,
    w.words 1 _ rfl,w.words 2 _ rfl,w.data,w.out⟩⟩

#print axioms paint
end WordRAM.FieldCPU.Repair.Reseat.Strip
