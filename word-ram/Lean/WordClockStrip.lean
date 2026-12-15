import WordClockBurst
import WordClockCycle
namespace WordRAM.FieldCPU.Repair.Reseat.Strip
open Ordinary Native ParityCode ParityMachine Native.Probe WordAudit.Clock
open WordAudit.Clock.Merge (value inside)
open Cycle (loc)
set_option maxHeartbeats 800000
set_option maxRecDepth 2500
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc p q stop start line alias d h c m g i k j :Nat}
    {C:Codec F f} {I:InputROM b f} {prog pre: List Code} {σ τ υ:State b f} {H:File b} 
    {xs:List Nat} {names labels color J:Nat→Nat}

def code (pc stop:Nat):List Code:=[
 .ordinary (.le (.reg 20) (.reg 21) stop),
 .ordinary (.dec (.reg 20) (.reg 20)),
 .ordinary (.mov (.reg 10) (.ptr 20)),
 .ordinary (.mov (.reg 10) (.ptr 10)),
 .ordinary (.mov (.reg 11) (.ptr 10)),
 .ordinary (.mov (.reg 12) (.ptr 11)),
 .ordinary (.mov (.reg 13) (.reg 22)),
 .ordinary (.le (.reg 23) (.reg 22) (pc+14)),
 .ordinary (.le (.ptr 22) (.reg 12) (pc+10)),
 .ordinary (.jump (pc+14)),
 .ordinary (.le (.reg 12) (.ptr 22) (pc+12)),
 .ordinary (.jump (pc+14)),
 .ordinary (.inc (.reg 13) (.reg 22)),
 .ordinary (.mov (.reg 13) (.ptr 13)),
 .ordinary (.dec (.reg 22) (.reg 22)),
 .ordinary (.dec (.reg 22) (.reg 22)),
 .ordinary (.dec (.reg 22) (.reg 22)),
 .ordinary (.mov (.reg 19) (.reg 22))] ++
 Burst.code 19 pc [.reg 12,.reg 13,.reg 10]

structure Keep (σ τ:State b f) :Prop where
  regs:∀i,Small b i→i≠10→i≠11→i≠12→i≠13→i≠19→i≠20→i≠22→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out
theorem Keep.trans (a:Keep σ τ) (z:Keep τ υ):Keep σ υ:=
  ⟨fun i h l m d f g j r=>(z.regs i h l m d f g j r).trans (a.regs i h l m d f g j r),
    z.data.trans a.data,z.out.trans a.out⟩
theorem Keep.high (a:Keep σ τ) (h:Small b i) (l:23<i):index τ i=index σ i:=
  a.regs i h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem finish (L:Lines b pc (code pc stop) prog) (pos:σ.pc.val=pc) (exit:Small b stop)
    (le:index σ 20≤index σ 21):
    Run C I prog ⟨σ,H⟩ (.step ⟨go σ stop,H⟩) 1 ∧ (go σ stop).pc.val=stop:=by
  refine ⟨.one (L.issue (i:=0) (op:=.le (.reg 20) (.reg 21) stop)
    (show 0<25 by decide) pos rfl ?_),idx_eq exit⟩
  change Next.step (if index σ 20≤index σ 21 then _ else _)=_
  rw [ite_eq_left le]

theorem fetch (L:Lines b pc (code pc stop) prog) (pos:σ.pc.val=pc)
    (lo:23<p) (la:23<alias) (ld:23<d) (lh:23<h)
    (r:index σ 20=p+1) (goOn:index σ 21≤p)
    (a:index σ p=alias) (b₀:index σ alias=d) (e:index σ d=h) (k₀:index σ h=c):
    ∃τ,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 7 ∧ τ.pc.val=pc+7 ∧
      Keep σ τ ∧ index τ 10=d ∧ index τ 12=c ∧ index τ 13=index σ 22 ∧
      index τ 20=p ∧ index τ 22=index σ 22:=by
  have cap:Small b (pc+25):=L.cap
  have room:Small b (p+1):=r ▸ inside σ 20
  have sa:Small b alias:=a ▸ inside σ p
  have sd:Small b d:=b₀ ▸ inside σ alias
  have sh:Small b h:=e ▸ inside σ d
  have sc:Small b c:=k₀ ▸ inside σ h
  have t₀:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨next σ,H⟩) 1:=by
    apply L.issue (i:=0) (op:=.le (.reg 20) (.reg 21) stop) (show 0<25 by decide) pos rfl
    change Next.step (if index σ 20≤index σ 21 then _ else _)=_
    rw [ite_eq_right (by omega:¬ index σ 20≤index σ 21)]
  let s0:=next σ
  have p1:s0.pc.val=pc+1:=nextpc pos (cap.down (by omega))
  let s1:=Probe.set s0 20 p
  have p2:s1.pc.val=pc+2:=setpc p1 (cap.down (by omega))
  have c1 (i:Nat) (sm:Small b i) (ne:i≠20):index s1 i=index s0 i:=set_index sm (room.down (by omega)) ne
  have h1:index s1 20=p:=set_ok (room.down (by omega))
  let s2:=Probe.set s1 10 alias
  have p3:s2.pc.val=pc+3:=setpc p2 (cap.down (by omega))
  have c2 (i:Nat) (sm:Small b i) (ne:i≠10):index s2 i=index s1 i:=set_index sm (room.down (by omega)) ne
  have h2:index s2 10=alias:=set_ok sa
  let s3:=Probe.set s2 10 d
  have p4:s3.pc.val=pc+4:=setpc p3 (cap.down (by omega))
  have c3 (i:Nat) (sm:Small b i) (ne:i≠10):index s3 i=index s2 i:=set_index sm (room.down (by omega)) ne
  have h3:index s3 10=d:=set_ok sd
  let s4:=Probe.set s3 11 h
  have p5:s4.pc.val=pc+5:=setpc p4 (cap.down (by omega))
  have c4 (i:Nat) (sm:Small b i) (ne:i≠11):index s4 i=index s3 i:=set_index sm (room.down (by omega)) ne
  have h4:index s4 11=h:=set_ok sh
  let s5:=Probe.set s4 12 c
  have p6:s5.pc.val=pc+6:=setpc p5 (cap.down (by omega))
  have c5 (i:Nat) (sm:Small b i) (ne:i≠12):index s5 i=index s4 i:=set_index sm (room.down (by omega)) ne
  have h5:index s5 12=c:=set_ok sc
  let s6:=Probe.set s5 13 (index σ 22)
  have p7:s6.pc.val=pc+7:=setpc p6 (cap.down (by omega))
  have c6 (i:Nat) (sm:Small b i) (ne:i≠13):index s6 i=index s5 i:=set_index sm (room.down (by omega)) ne
  have h6:index s6 13=(index σ 22):=set_ok (inside σ 22)
  have stay (i:Nat) (sm:Small b i) (x:i≠10) (y:i≠11) (z:i≠12) (w:i≠13) (t:i≠20):
      index s6 i=index σ i:=by rw [c6 i sm (by omega),c5 i sm (by omega),c4 i sm (by omega),c3 i sm (by omega),c2 i sm (by omega),c1 i sm (by omega)];rfl
  have t1:dispatch C I.data s0 (.dec (.reg 20) (.reg 20))=.step s1:=by
    change Next.step (Probe.set s0 20 (index σ 20-1))=_
    rw [r];rfl
  have t2:dispatch C I.data s1 (.mov (.reg 10) (.ptr 20))=.step s2:=by
    change Next.step (Probe.set s1 10 (labelAt s1 (.ptr 20)))=_
    rw [Merge.value,h1,c1 p (room.down (by omega)) (by omega)]
    have key:index s0 p=alias:=a
    rw [key]
  have t3:dispatch C I.data s2 (.mov (.reg 10) (.ptr 10))=.step s3:=by
    change Next.step (Probe.set s2 10 (labelAt s2 (.ptr 10)))=_
    rw [Merge.value,h2,c2 alias sa (by omega),c1 alias sa (by omega)]
    have key:index s0 alias=d:=b₀
    rw [key]
  have t4:dispatch C I.data s3 (.mov (.reg 11) (.ptr 10))=.step s4:=by
    change Next.step (Probe.set s3 11 (labelAt s3 (.ptr 10)))=_
    rw [Merge.value,h3,c3 d sd (by omega),c2 d sd (by omega),c1 d sd (by omega)]
    have key:index s0 d=h:=e
    rw [key]
  have t5:dispatch C I.data s4 (.mov (.reg 12) (.ptr 11))=.step s5:=by
    change Next.step (Probe.set s4 12 (labelAt s4 (.ptr 11)))=_
    rw [Merge.value,h4,c4 h sh (by omega),c3 h sh (by omega),c2 h sh (by omega),c1 h sh (by omega)]
    have key:index s0 h=c:=k₀
    rw [key]
  have t6:dispatch C I.data s5 (.mov (.reg 13) (.reg 22))=.step s6:=by
    change Next.step (Probe.set s5 13 (index s5 22))=_
    rw [c5 22 (room.down (by omega)) (by omega),c4 22 (room.down (by omega)) (by omega),c3 22 (room.down (by omega)) (by omega),c2 22 (room.down (by omega)) (by omega),c1 22 (room.down (by omega)) (by omega)];rfl
  have path:Run C I prog ⟨σ,H⟩ (.step ⟨s6,H⟩) 7:=
    .more t₀
    (.more (L.issue (i:=1) (show 1<25 by decide) p1 rfl t1)
    (.more (L.issue (i:=2) (show 2<25 by decide) p2 rfl t2)
    (.more (L.issue (i:=3) (show 3<25 by decide) p3 rfl t3)
    (.more (L.issue (i:=4) (show 4<25 by decide) p4 rfl t4)
    (.more (L.issue (i:=5) (show 5<25 by decide) p5 rfl t5)
    (.one (L.issue (i:=6) (show 6<25 by decide) p6 rfl t6)))))))
  refine ⟨s6,path,p7,⟨fun i x y z t r _ q _=>stay i x y z t r q,rfl,rfl⟩,?_,?_,h6,?_,
    stay 22 (room.down (by omega)) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · rw [c6 10 (room.down (by omega)) (by omega),c5 10 (room.down (by omega)) (by omega),c4 10 (room.down (by omega)) (by omega),h3]
  · rw [c6 12 (room.down (by omega)) (by omega),h5]
  · rw [c6 20 (room.down (by omega)) (by omega),c5 20 (room.down (by omega)) (by omega),c4 20 (room.down (by omega)) (by omega),c3 20 (room.down (by omega)) (by omega),c2 20 (room.down (by omega)) (by omega),h1]

#print axioms fetch
end WordRAM.FieldCPU.Repair.Reseat.Strip
