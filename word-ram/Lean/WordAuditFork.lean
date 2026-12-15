import WordAuditDeck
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

namespace Foreign.Bisect
open WordAudit.Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


def code (pc stop:Nat) : List Code := [
  .ordinary (.mov (.reg 6) (.ptr 7)),
  .ordinary (.inc (.reg 7) (.reg 7)),
  .ordinary (.le (.ptr 7) (.reg 2) (pc+8)),
  .capture .outer (.ptr 6),
  .branch .zero line (pc+6),
  .ordinary (.inc (.reg 7) (.reg 7)),
  .ordinary (.mov (.reg 7) (.ptr 7)),
  .ordinary (.jump pc),
  .ordinary (.mov (.reg 6) (.ptr 6)),
  .ordinary (.jump stop)]

structure Desk (sc:Scalars P) (u:Input F P) (x:Sheet F P) (k j:Nat)
    (H:File b) (name:Nat→Nat) (tag:Nat→Nat→Int) (mapping:Coord→Option Nat)
    (c g top m r w:Nat) (V:Store) : Prop where
  store:Directory H.aux x j name tag mapping c top m r w (grand u) V
  layout:Layout sc u x k j H.aux mapping r w c g
  slot:atReg H.env .dig c
  parent:atReg H.env .inner g
  count:atReg H.env .labels (grand u)
  one:atReg H.env .scale (1:Nat)
  two:atReg H.env .terms (2:Nat)
  three:atReg H.env .blocks (3:Nat)
  minus:atReg H.env .old (-1)
  four:Small b 4

def target (sc:Scalars P) (u:Input F P) (x:Sheet F P) (k j:Nat) :=
  grade (grand u) (destination sc u x k j)

def update (H:File b) (p:Nat) := {H with env:=WordRAM.bind H.env .outer p}

theorem Desk.updateAt (eq:Desk sc u x k j H name tag mapping c g top m r w V) (p:Nat) :
    Desk sc u x k j (update H p) name tag mapping c g top m r w V :=
  ⟨eq.store,eq.layout,eq.slot,eq.parent,eq.count,eq.one,eq.two,eq.three,eq.minus,eq.four⟩

def fork (σ:State b f) (pc:Nat) (takeRight:Prop) [Decidable takeRight] :=
  if takeRight then go σ (pc+6) else set (go σ (pc+5)) 7 (index σ 7+1)

theorem decideAt (L:Lines b pc (code pc stop) prog) (atPc:σ.pc.val=pc+3)
    (pre:Ready sc u x.pre) (mj:j∈x.book.cs)
    (eq:Desk sc u x k j H name tag mapping c g top m r w V)
    (src:Bids (grand u) sc x δ j tag) (mi:i∈chosen x j) (li:labelAt σ (.ptr 6)=name i) :
    ∃t,Run C I prog ⟨σ,H⟩
      (.step ⟨fork σ pc (key (grand u) tag i≤target sc u x k j),update H (name i)⟩) t ∧
      t≤13+96*grand u := by
  have cap:Small b (pc+10):=L.cap
  let Y:=update H (name i)
  have mv:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨next σ,Y⟩) 3:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [atPc,L.line _ (show 3<10 by decide)]
    have e:=Do.capture (C:=C) (I:=I) (σ:=σ) (H:=H) .outer (.ptr 6)
    rw [li] at e
    exact e
  have axis:Small b (name i):=eq.store.bound.down (Nat.le_of_lt (eq.store.ages.lt _
    (List.mem_filter.mp mi).1))
  have reg:Registers Y.env (name i) c g:=
    ⟨eq.one,eq.two,eq.three,eq.minus,by simp [Y,update,atReg,WordRAM.bind,decode (nat_fits axis)],
      eq.slot,eq.parent,eq.four⟩
  obtain ⟨z,t,ev,_,fee,result,_⟩:=scan_exact pre mj eq.store eq.layout src mi reg eq.count
  have branch:=Do.branch (C:=C) (I:=I) (σ:=next σ) (H:=Y) (target:=pc+6) Eval.zero ev
  unfold WordRAM.Native.chosen at branch
  have flip:z≤0 ↔ key (grand u) tag i≤target sc u x k j:=by simpa [Merge.key,target] using zero_gate _ _ result
  simp [flip] at branch
  have pos:(next σ).pc.val=pc+4:=nextpc atPc (cap.down (by omega))
  have pos':(next (next σ)).pc.val=pc+5:=nextpc pos (cap.down (by omega))
  unfold fork
  split
  next test =>
    rw [ite_eq_left test] at branch
    refine ⟨_,.more mv (.one (p:=1+t+4) ?_),by omega⟩
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [pos,L.line _ (show 4<10 by decide)]
    exact branch
  next test =>
    rw [ite_eq_right test] at branch
    have e:WordRAM.Native.Tick C I prog ⟨next σ,Y⟩ (.step ⟨next (next σ),Y⟩) (1+t+4):=by
      unfold WordRAM.Native.Tick WordRAM.Native.fetch
      rw [pos,L.line _ (show 4<10 by decide)]
      exact branch
    have h:=L.issue (C:=C) (I:=I) (H:=Y) (i:=5) (op:=.inc (.reg 7) (.reg 7))
      (τ:=set (next (next σ)) 7 (index σ 7+1)) (show 5<10 by decide) pos' rfl rfl
    rw [show next (next σ)=go σ (pc+5) from stepEq pos' rfl rfl rfl] at h e
    exact ⟨_,.more mv (.more e (.one h)),by omega⟩

#print axioms decideAt
end Foreign.Bisect
end WordAudit
