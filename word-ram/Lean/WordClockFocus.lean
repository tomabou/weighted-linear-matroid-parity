import WordClockWorkspace

namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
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


namespace Repair
open Native.Consult (Saved)
open Native.Probe (index)
open StencilPort (header)
open WordAudit.Clock.Heap (Touched)

variable {σ τ:State b f} {base len:Nat} {t:TensorBlocks.Table}


open Native.Probe (Lines set setpc nextpc set_index set_ok)
open Native.Consult (Cursor Header)
open WordAudit.Clock.Merge (inside value)
variable {prog:List Code} {goAt done gate i j p z:Nat} {I:InputROM b f} {name:Nat→Nat}
  {line:ForestLine.Executable.Frontline F P}

def focus (done gate:Nat) : List Code := [
  .ordinary (.mov (.reg 4) (.ptr 15)),
  .ordinary (.le (.reg 4) (.reg 2) done),
  .ordinary (.inc (.reg 4) (.reg 4)),
  .ordinary (.inc (.reg 4) (.reg 4)),
  .ordinary (.inc (.reg 4) (.reg 4)),
  .ordinary (.mov (.reg 4) (.ptr 4)),
  .ordinary (.inc (.reg 7) (.reg 4)),
  .ordinary (.mov (.reg 4) (.ptr 4)),
  .ordinary (.mov (.reg 7) (.ptr 7)),
  .ordinary (.mov (.reg 9) (.reg 16)),
  .ordinary (.jump gate)]

structure Nudge (σ τ:State b f) : Prop where
  keep:∀i,Small b i→i≠4→i≠7→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem Nudge.thenSet {i:Nat} (e:Nudge σ τ) (fit:Small b i) (chosen:i=4∨i=7) (k:Nat) :
    Nudge σ (set τ i k):=
  ⟨fun j h a d=>(set_index h fit (by omega)).trans (e.keep j h a d),e.data,e.out⟩

theorem Nudge.visibleEq (e:Nudge σ τ) (X:Tape F) : visible X τ=visible X σ := by
  unfold visible
  congr 1
  funext i
  split
  next hi=>exact e.keep _ hi.2 (by omega) (by omega)
  rfl

theorem Nudge.parked (e:Nudge σ τ) (p:Parked C x X t N D n σ)
    (cap:Small b 26) : Parked C x X t N D n τ := by
  refine ⟨?_,e.data.trans p.data,e.out.trans p.out,?_,?_,?_⟩
  · intro i h low keep
    rw [e.keep _ h (by omega) (by omega)];exact p.fixed _ h low keep
  · intro i h low
    rw [e.keep _ h (by omega) (by omega)];exact p.low _ h low
  · intro i a d
    rw [e.keep _ (cap.down (by omega)) (by omega) (by omega)];exact p.saved _ a d
  rw [e.keep _ (cap.down (by omega)) (by omega) (by omega),p.count]

theorem startProbe (L:Lines b pc (focus done gate) prog) (atPc:σ.pc.val=pc)
    (pos:index σ 15=base) (zero:index σ 2=0) (fd:Small b done) (cap:Small b 26) :
    ∃τ,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) 2 ∧
      τ.pc.val=(if index σ base=0 then done else pc+2) ∧
      index τ 4=index σ base ∧ Nudge σ τ := by
  have room:Small b (pc+11):=L.cap
  let s:=set σ 4 (labelAt σ (.ptr 15))
  have init:Nudge σ σ:=⟨fun _ _ _ _=>rfl,rfl,rfl⟩
  have nud:Nudge σ s:=init.thenSet (cap.down (by omega)) (.inl rfl) _
  have p1:s.pc.val=pc+1:=setpc atPc (room.down (by omega))
  have r4:index s 4=index σ base:=by unfold s;rw [value,set_ok (inside σ _),pos]
  have s2:index s 2=0:=(nud.keep _ (cap.down (by omega)) (by decide) (by decide)).trans zero
  have chk:Native.Tick C I prog ⟨s,H⟩
      (.step ⟨if index σ base=0 then go s done else next s,H⟩) 1:=by
    apply L.issue (i:=1) (op:=.le (.reg 4) (.reg 2) done) (show 1<11 by decide) p1 rfl
    change Next.step (if index s 4≤index s 2 then _ else _)=_
    simp only [r4,s2,Nat.le_zero]
  refine ⟨_,.more (L.issue (i:=0) (op:=.mov (.reg 4) (.ptr 15))
    (τ:=s) (show 0<11 by decide) atPc rfl rfl) (.one chk),?_⟩
  split
  · exact ⟨idx_eq fd,r4,⟨nud.keep,nud.data,nud.out⟩⟩
  exact ⟨nextpc p1 (room.down (by omega)),r4,⟨nud.keep,nud.data,nud.out⟩⟩

#print axioms startProbe
end Repair
end WordRAM.FieldCPU


