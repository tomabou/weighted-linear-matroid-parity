import WordFieldPortal
/-! Save and restore the operand registers shared with the release
module. On success the address moves from scratch 6 to register 20. -/
namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Out b f}
open StencilRelink (Buffer Frame)
open FiveStore (Store Op)
open FiveStoreBudget (tick credit adds forced)
open FiveBill (cells touches)
open RollKernel (Recipe)
open PortBill (physical)
open FiveBound (width)
variable {X Y : Tape F} {N w m D ret : Nat} {S T : FiveStore.Store F} {op : Op F}
  {front back : List Code} {a : Recipe .rect (2*k) (4*k+1)}

namespace Portal
open WordAudit.Foreign.Notify (segments)
open WordRAM.Native.Probe (Lines)

open Joined (Exits exits save reload)
open WordAudit.Foreign.Select (block)


open WordRAM.Native.Probe (index set set_index set_ok setpc)
variable {σ τ : State b f} {I : InputROM b f}

theorem moved {i : Nat} (j : Nat) : index (set σ i (index τ j)) i=index τ j :=
  set_ok (τ.ix (idx b j)).isLt

theorem push (L : Lines b pc save q) (pos : σ.pc.val=pc) (lim : Small b 20) :
    ∃ τ, Native.Run C I q ⟨σ,H⟩ (.step ⟨τ,H⟩) 4 ∧ τ.pc.val=pc+4 ∧
      index τ 2=0 ∧ index τ 19=index σ 9 ∧ index τ 18=index σ 6 ∧ index τ 17=index σ 2 ∧
      (∀ i, Small b i → i≠2 → i≠19 → i≠18 → i≠17 → index τ i=index σ i) ∧
      τ.data=σ.data ∧ τ.out=σ.out := by
  let x1:=set σ 17 (index σ 2)
  let x2:=set x1 18 (index σ 6)
  let x3:=set x2 19 (index σ 9)
  let x4:=set x3 2 0
  have p1 : x1.pc.val=pc+1 := setpc pos (L.cap.down (by change _≤pc+4;omega))
  have p2 : x2.pc.val=pc+2 := setpc p1 (L.cap.down (by change _≤pc+4;omega))
  have p3 : x3.pc.val=pc+3 := setpc p2 (L.cap.down (by change _≤pc+4;omega))
  have p4 : x4.pc.val=pc+4 := setpc p3 (L.cap.down (by change _≤pc+4;omega))
  have e0 : Native.Tick C I q ⟨σ,H⟩ (.step ⟨x1,H⟩) 1 := by
    refine L.issue (i:=0) (by change _<4;decide) pos (op:=.mov (.reg 17) (.reg 2)) rfl rfl
  have e1 : Native.Tick C I q ⟨x1,H⟩ (.step ⟨x2,H⟩) 1 := by
    refine L.issue (i:=1) (by change _<4;decide) p1 (op:=.mov (.reg 18) (.reg 6)) rfl ?_
    change Next.step (set x1 18 (index x1 6))=_
    rw [set_index (lim.down (show 6≤20 by decide)) (lim.down (show 17≤20 by decide)) (by decide)]
  have e2 : Native.Tick C I q ⟨x2,H⟩ (.step ⟨x3,H⟩) 1 := by
    refine L.issue (i:=2) (by change _<4;decide) p2 (op:=.mov (.reg 19) (.reg 9)) rfl ?_
    change Next.step (set x2 19 (index x2 9))=_
    rw [set_index (lim.down (show 9≤20 by decide)) (lim.down (show 18≤20 by decide)) (by decide),set_index (lim.down (show 9≤20 by decide)) (lim.down (show 17≤20 by decide)) (by decide)]
  have e3 : Native.Tick C I q ⟨x3,H⟩ (.step ⟨x4,H⟩) 1 := by
    refine L.issue (i:=3) (by change _<4;decide) p3 (op:=.lit (.reg 2) 0) rfl rfl
  refine ⟨x4,((Native.Run.one e0).append (.one e1)).append ((Native.Run.one e2).append (.one e3)),p4,?_,?_,?_,?_,?_,rfl,rfl⟩
  · rw [set_ok (lim.down (show 0≤20 by decide))]
  · rw [set_index (lim.down (show 19≤20 by decide)) (lim.down (show 2≤20 by decide)) (by decide),moved 9]
  · rw [set_index (lim.down (show 18≤20 by decide)) (lim.down (show 2≤20 by decide)) (by decide),set_index (lim.down (show 18≤20 by decide)) (lim.down (show 19≤20 by decide)) (by decide),moved 6]
  · rw [set_index (lim.down (show 17≤20 by decide)) (lim.down (show 2≤20 by decide)) (by decide),set_index (lim.down (show 17≤20 by decide)) (lim.down (show 19≤20 by decide)) (by decide),set_index (lim.down (show 17≤20 by decide)) (lim.down (show 18≤20 by decide)) (by decide),moved 2]
  intro i si a b₁ c d
  rw [set_index si (lim.down (show 2≤20 by decide)) a,set_index si (lim.down (show 19≤20 by decide)) b₁,set_index si (lim.down (show 18≤20 by decide)) c,set_index si (lim.down (show 17≤20 by decide)) d]

theorem pop (L : Lines b pc (reload ret) q) (pos : σ.pc.val=pc) (lim : Small b 20)
    (stop : Small b ret) :
    ∃ τ, Native.Run C I q ⟨σ,H⟩ (.step ⟨τ,H⟩) 5 ∧ τ.pc.val=ret ∧
      index τ 9=index σ 19 ∧ index τ 6=index σ 18 ∧ index τ 2=index σ 17 ∧ index τ 20=index σ 6 ∧
      (∀ i, Small b i → i≠9 → i≠6 → i≠2 → i≠20 → index τ i=index σ i) ∧
      τ.data=σ.data ∧ τ.out=σ.out := by
  let x1:=set σ 20 (index σ 6)
  let x2:=set x1 2 (index σ 17)
  let x3:=set x2 6 (index σ 18)
  let x4:=set x3 9 (index σ 19)
  have p1 : x1.pc.val=pc+1 := setpc pos (L.cap.down (by change _≤pc+5;omega))
  have p2 : x2.pc.val=pc+2 := setpc p1 (L.cap.down (by change _≤pc+5;omega))
  have p3 : x3.pc.val=pc+3 := setpc p2 (L.cap.down (by change _≤pc+5;omega))
  have p4 : x4.pc.val=pc+4 := setpc p3 (L.cap.down (by change _≤pc+5;omega))
  have e0 : Native.Tick C I q ⟨σ,H⟩ (.step ⟨x1,H⟩) 1 := by
    refine L.issue (i:=0) (by change _<5;decide) pos (op:=.mov (.reg 20) (.reg 6)) rfl rfl
  have e1 : Native.Tick C I q ⟨x1,H⟩ (.step ⟨x2,H⟩) 1 := by
    refine L.issue (i:=1) (by change _<5;decide) p1 (op:=.mov (.reg 2) (.reg 17)) rfl ?_
    change Next.step (set x1 2 (index x1 17))=_
    rw [set_index (lim.down (show 17≤20 by decide)) (lim.down (show 20≤20 by decide)) (by decide)]
  have e2 : Native.Tick C I q ⟨x2,H⟩ (.step ⟨x3,H⟩) 1 := by
    refine L.issue (i:=2) (by change _<5;decide) p2 (op:=.mov (.reg 6) (.reg 18)) rfl ?_
    change Next.step (set x2 6 (index x2 18))=_
    rw [set_index (lim.down (show 18≤20 by decide)) (lim.down (show 2≤20 by decide)) (by decide),set_index (lim.down (show 18≤20 by decide)) (lim.down (show 20≤20 by decide)) (by decide)]
  have e3 : Native.Tick C I q ⟨x3,H⟩ (.step ⟨x4,H⟩) 1 := by
    refine L.issue (i:=3) (by change _<5;decide) p3 (op:=.mov (.reg 9) (.reg 19)) rfl ?_
    change Next.step (set x3 9 (index x3 19))=_
    rw [set_index (lim.down (show 19≤20 by decide)) (lim.down (show 6≤20 by decide)) (by decide),set_index (lim.down (show 19≤20 by decide)) (lim.down (show 2≤20 by decide)) (by decide),set_index (lim.down (show 19≤20 by decide)) (lim.down (show 20≤20 by decide)) (by decide)]
  have e4 : Native.Tick C I q ⟨x4,H⟩ (.step ⟨go x4 ret,H⟩) 1 :=
    L.issue (i:=4) (by change 4<5;decide) p4 (op:=.jump ret) rfl rfl
  refine ⟨go x4 ret,(((Native.Run.one e0).append (.one e1)).append (.one e2)).append ((Native.Run.one e3).append (.one e4)),idx_eq stop,?_,?_,?_,?_,?_,rfl,rfl⟩
  · change index x4 9=_
    rw [moved 19]
  · change index x4 6=_
    rw [set_index (lim.down (show 6≤20 by decide)) (lim.down (show 9≤20 by decide)) (by decide),moved 18]
  · change index x4 2=_
    rw [set_index (lim.down (show 2≤20 by decide)) (lim.down (show 9≤20 by decide)) (by decide),set_index (lim.down (show 2≤20 by decide)) (lim.down (show 6≤20 by decide)) (by decide),moved 17]
  · change index x4 20=_
    rw [set_index (lim.down (show 20≤20 by decide)) (lim.down (show 9≤20 by decide)) (by decide),set_index (lim.down (show 20≤20 by decide)) (lim.down (show 6≤20 by decide)) (by decide),set_index (lim.down (show 20≤20 by decide)) (lim.down (show 2≤20 by decide)) (by decide),moved 6]
  intro i si a b₁ c d
  change index x4 i=_
  rw [set_index si (lim.down (show 9≤20 by decide)) a,set_index si (lim.down (show 6≤20 by decide)) b₁,set_index si (lim.down (show 2≤20 by decide)) c,set_index si (lim.down (show 20≤20 by decide)) d]

theorem arm (L : Lines b pc activate q) (pos : σ.pc.val=pc) (lim : Small b 24) :
    ∃ τ, Native.Run C I q ⟨σ,H⟩ (.step ⟨τ,H⟩) 2 ∧ τ.pc.val=pc+2 ∧
      index τ 6=index σ 21 ∧ index τ 9=index σ 24 ∧
      (∀ i, Small b i → i≠9 → i≠6 → index τ i=index σ i) ∧
      τ.data=σ.data ∧ τ.out=σ.out := by
  let x1:=set σ 6 (index σ 21)
  let x2:=set x1 9 (index σ 24)
  have p1 : x1.pc.val=pc+1:=setpc pos (L.cap.down (by change _≤pc+2;omega))
  have p2 : x2.pc.val=pc+2:=setpc p1 L.cap
  have e0 : Native.Tick C I q ⟨σ,H⟩ (.step ⟨x1,H⟩) 1 :=
    L.issue (i:=0) (by decide) pos (op:=.mov (.reg 6) (.reg 21)) rfl rfl
  have e1 : Native.Tick C I q ⟨x1,H⟩ (.step ⟨x2,H⟩) 1 := by
    refine L.issue (i:=1) (by decide) p1 (op:=.mov (.reg 9) (.reg 24)) rfl ?_
    change Next.step (set x1 9 (index x1 24))=_
    rw [set_index lim (lim.down (show 6≤24 by decide)) (by decide)]
  refine ⟨x2,.more e0 (.one e1),p2,?_,?_,?_,rfl,rfl⟩
  · rw [set_index (lim.down (show 6≤24 by decide)) (lim.down (show 9≤24 by decide)) (by decide),moved 21]
  · rw [moved 24]
  intro i si a b₁
  rw [set_index si (lim.down (show 9≤24 by decide)) a,set_index si (lim.down (show 6≤24 by decide)) b₁]

#print axioms push
#print axioms pop
#print axioms arm
end Portal
end WordRAM.FieldCPU
