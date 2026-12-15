import WordAuditReview
import WordCPUFork
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Notify
open WordAudit.Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open PortChart.Exit.Doorway (Sites)
open PortEpoch.Physical.Sparse (bitReal)

variable {miss e:Nat}

def route (start stop miss:Nat) : List Code := [
  .lit .blk 4,.lit .seen 5,
  .capture .inner (.reg 14),.capture .labels (.reg 15),.capture .outer (.reg 16),
  .branch .zero review miss,.branch .zero direct start,
  .ordinary (.mov (.reg 6) (.reg 16)),.ordinary (.jump stop)]

def mark (H:File b) (reg:Reg) (z:Int) := {H with env:=WordRAM.bind H.env reg z}

def staged (H:File b) (g n e:Nat) :=
  mark (mark (mark (mark (mark H .blk 4) .seen 5) .inner g) .labels n) .outer e

theorem prime (L:Lines b pc (route start stop miss) prog) (atPc:σ.pc.val=pc)
    (small:Small b 16) (parent:index σ 14=g) (count:index σ 15=n) (entryAt:index σ 16=e)
    (eq:Equipped x j H name tag mapping c top m r w n V H.aux) :
    let Y:=staged H g n e
    Run C I prog ⟨σ,H⟩ (.step ⟨go σ (pc+5),Y⟩) 11 ∧
    Equipped x j Y name tag mapping c top m r w n V Y.aux ∧ CursorRegs Y.env n c g e := by
  intro Y
  have lim:Small b (pc+9):=L.cap
  have f4:Fits b (4:Int):=nat_fits (small.down (by decide : 4≤16))
  have f5:Fits b (5:Int):=nat_fits (small.down (by decide : 5≤16))
  have sg:Small b g:=by rw [←parent];exact inside σ 14
  have sn:Small b n:=by rw [←count];exact inside σ 15
  have se:Small b e:=by rw [←entryAt];exact inside σ 16
  let A:=mark H .blk 4
  let B:=mark A .seen 5
  let T:=mark B .inner g
  let U:=mark T .labels n
  let s:=next σ
  let t:=next s
  let v:=next t
  let w₀:=next v
  have p1:s.pc.val=pc+1:=nextpc atPc (lim.down (by omega))
  have p2:t.pc.val=pc+2:=nextpc p1 (lim.down (by omega))
  have p3:v.pc.val=pc+3:=nextpc p2 (lim.down (by omega))
  have p4:w₀.pc.val=pc+4:=nextpc p3 (lim.down (by omega))
  have p5:(next w₀).pc.val=pc+5:=nextpc p4 (lim.down (by omega))
  have a0:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨s,A⟩) 1:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    have eq:=L.line 0 (show 0<9 by decide)
    rw [Nat.add_zero] at eq
    rw [atPc,eq]
    exact Do.lit .blk f4
  have a1:WordRAM.Native.Tick C I prog ⟨s,A⟩ (.step ⟨t,B⟩) 1:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p1,L.line 1 (show 1<9 by decide)]
    exact Do.lit .seen f5
  have a2:WordRAM.Native.Tick C I prog ⟨t,B⟩ (.step ⟨v,T⟩) 3:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p2,L.line 2 (show 2<9 by decide)]
    have a:=Do.capture (C:=C) (I:=I) (σ:=t) (H:=B) .inner (.reg 14)
    rw [show labelAt t (.reg 14)=g from parent] at a
    exact a
  have a3:WordRAM.Native.Tick C I prog ⟨v,T⟩ (.step ⟨w₀,U⟩) 3:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p3,L.line 3 (show 3<9 by decide)]
    have a:=Do.capture (C:=C) (I:=I) (σ:=v) (H:=T) .labels (.reg 15)
    rw [show labelAt v (.reg 15)=n from count] at a
    exact a
  have a4:WordRAM.Native.Tick C I prog ⟨w₀,U⟩ (.step ⟨go σ (pc+5),Y⟩) 3:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p4,L.line 4 (show 4<9 by decide)]
    have a:=Do.capture (C:=C) (I:=I) (σ:=w₀) (H:=U) .outer (.reg 16)
    rw [show labelAt w₀ (.reg 16)=e from entryAt] at a
    rw [←show next w₀=go σ (pc+5) from stepEq p5 rfl rfl rfl]
    exact a
  have g₀:atReg T.env .inner g:=by simp [T,mark,atReg,WordRAM.bind,decode (nat_fits sg)]
  have n₀:atReg U.env .labels n:=by simp [U,mark,atReg,WordRAM.bind,decode (nat_fits sn)]
  have e₀:atReg Y.env .outer e:=by simp [Y,staged,mark,atReg,WordRAM.bind,decode (nat_fits se)]
  have four:atReg A.env .blk (4:Nat):=by simp [A,mark,atReg,WordRAM.bind,decode f4]
  have five:atReg B.env .seen (5:Nat):=by simp [B,mark,atReg,WordRAM.bind,decode f5]
  exact ⟨.more a0 (.more a1 (.more a2 (.more a3 (.one a4)))),
    ⟨eq.preserved,eq.store,eq.slot,eq.one,eq.minus,⟨eq.args.terms,eq.args.blocks,eq.args.width⟩,eq.safe⟩,
    ⟨eq.one,eq.slot,n₀,g₀,e₀,four,five⟩⟩


def splitAt (σ:State b f) (start stop miss:Nat) (on gate:Bool) :=
  if on then
    if gate then go (set σ 6 (index σ 16)) stop else go σ start
  else go σ miss

theorem route_run (L:Lines b pc (route start stop miss) prog) (atPc:σ.pc.val=pc)
    (small:Small b 16) (parent:index σ 14=g) (count:index σ 15=grand u) (entryAt:index σ 16=e)
    (eq:Equipped x j H name tag mapping c top m r w (grand u) V H.aux)
    (pre:Ready sc u x.pre) (sites:Sites pre.state k) (p:Panel sc u x k j H.aux c g e) :
    let Y:=staged H g (grand u) e
    ∃cost,Run C I prog ⟨σ,H⟩ (.step ⟨splitAt σ start stop miss (revealed sc u x k j)
      (x.book.sets j (entry x k)),Y⟩) cost ∧
      Equipped x j Y name tag mapping c top m r w (grand u) V Y.aux ∧ cost≤33+28*grand u := by
  intro Y
  obtain ⟨init,kept,regs⟩:=prime (C:=C) (I:=I) L atPc small parent count entryAt eq
  obtain ⟨ev,ev'⟩:=reveals pre sites p regs
  let s:=go σ (pc+5)
  have lim:Small b (pc+9):=L.cap
  have p5:s.pc.val=pc+5:=idx_eq (lim.down (by omega))
  have p6:(next s).pc.val=pc+6:=nextpc p5 (lim.down (by omega))
  have p7:(next (next s)).pc.val=pc+7:=nextpc p6 (lim.down (by omega))
  have step:WordRAM.Native.Tick C I prog ⟨s,Y⟩
      (.step ⟨if revealed sc u x k j then next s else go σ miss,Y⟩) (1+(6+28*grand u)+4):=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p5,L.line _ (show 5<9 by decide)]
    have h:=Do.branch (C:=C) (I:=I) (σ:=s) (H:=Y) (target:=miss) Eval.zero ev
    unfold WordRAM.Native.chosen bit at h
    cases act:revealed sc u x k j <;> rw [act] at h <;> exact h
  have step':WordRAM.Native.Tick C I prog ⟨next s,Y⟩
      (.step ⟨if x.book.sets j (entry x k) then next (next s) else go σ start,Y⟩) 9:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p6,L.line _ (show 6<9 by decide)]
    have h:=Do.branch (C:=C) (I:=I) (σ:=next s) (H:=Y) (target:=start) Eval.zero ev'
    unfold WordRAM.Native.chosen bit at h
    cases act:x.book.sets j (entry x k) <;> rw [act] at h <;> exact h
  let t:=set (next (next s)) 6 (index σ 16)
  have p8:t.pc.val=pc+8:=setpc p7 (lim.down (by omega))
  have tail:Run C I prog ⟨next (next s),Y⟩
      (.step ⟨go (set σ 6 (index σ 16)) stop,Y⟩) 2:=
    .more (L.issue (i:=7) (op:=.mov (.reg 6) (.reg 16)) (τ:=t)
      (show 7<9 by decide) p7 rfl rfl)
      (.one (L.issue (i:=8) (op:=.jump stop) (show 8<9 by decide) p8 rfl rfl))
  unfold splitAt
  split
  next yes =>
    rw [ite_eq_left yes] at step
    split
    next gate =>
      rw [ite_eq_left gate] at step'
      exact ⟨_,init.append (.more step (.more step' tail)),kept,by omega⟩
    next gate =>
      rw [ite_eq_right gate] at step'
      exact ⟨_,init.append (.more step (.one step')),kept,by omega⟩
  next no =>
    rw [ite_eq_right no] at step
    exact ⟨_,init.append (.one step),kept,by omega⟩

#print axioms route_run

#print axioms prime
end Foreign.Notify
end WordAudit
