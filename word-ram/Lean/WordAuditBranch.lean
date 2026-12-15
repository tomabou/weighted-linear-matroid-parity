import WordAuditMask
import WordCPUProbe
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

namespace Foreign
open WordRAM.Native WordRAM.Ordinary
variable {saved:Mem b}
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

def short (dest:Nat) : List Code :=
  [.capture .outer (.ptr 6),.capture .inner (.ptr 7),
    .execute true prepare,.branch .zero compareRank dest]

structure Equipped (x:Sheet F P) (j:Nat) (H:File b) (name:Nat→Nat)
    (tag:Nat→Nat→Int) (mapping:Coord→Option Nat)
    (c top m r w n:Nat) (V:Store) (original:Mem b) : Prop where
  preserved:Keep original H.aux
  store:Directory H.aux x j name tag mapping c top m r w n V
  slot:atReg H.env .dig c
  one:atReg H.env .scale 1
  minus:atReg H.env .old (-1)
  args:Call H.env 2 r w
  safe:Room b 2 1 2 w

theorem zero_gate {z:Int} (a d:Int) (h:a≤d ↔ sign z ≠ .gt) :
    ((0:Int)<0 ∨ (0:Int)=0 ∧ z≤0) ↔ a≤d := by
  rw [h]
  unfold sign
  split <;> simp_all
  all_goals try omega

theorem short_run (eq:Equipped x j H name tag mapping c top m r w (grand u) V saved)
    (_src:Bids (grand u) sc x δ j tag) (mi:i∈chosen x j) (mv:v∈chosen x j)
    (l:labelAt σ (.ptr 6)=name i) (p:labelAt σ (.ptr 7)=name v)
    (target:Nat) (a0:WordRAM.Native.fetch prog σ=.capture .outer (.ptr 6))
    (a1:WordRAM.Native.fetch prog (next σ)=.capture .inner (.ptr 7))
    (a2:WordRAM.Native.fetch prog (next (next σ))=.execute true prepare)
    (a3:WordRAM.Native.fetch prog (next (next (next σ)))=.branch .zero compareRank target) :
    ∃H' t,Run C I prog ⟨σ,H⟩
      (.step ⟨if grade (grand u) (tag i)≤grade (grand u) (tag v)
        then go (next (next (next σ))) target else next (next (next (next σ))),H'⟩) t ∧
      Equipped x j H' name tag mapping c top m r w (grand u) V saved ∧
      t≤31 := by
  let A:File b:={H with env:=bind H.env .outer (name i)}
  let B:File b:={A with env:=bind A.env .inner (name v)}
  have e₀:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨next σ,A⟩) 3:=by
    unfold WordRAM.Native.Tick
    simp only [a0]
    have e:=Do.capture (C:=C) (I:=I) (σ:=σ) (H:=H) .outer (.ptr 6)
    rw [l] at e
    exact e
  have e₁:WordRAM.Native.Tick C I prog ⟨next σ,A⟩ (.step ⟨next (next σ),B⟩) 3:=by
    unfold WordRAM.Native.Tick
    simp only [a1]
    have e:=Do.capture (C:=C) (I:=I) (σ:=next σ) (H:=A) .inner (.ptr 7)
    have t:labelAt (next σ) (.ptr 7)=name v:=p
    rw [t] at e
    exact e
  have oi:Small b (name i):=eq.store.bound.down (Nat.le_of_lt (eq.store.ages.lt _
    (List.mem_filter.mp mi).1))
  have ov:Small b (name v):=eq.store.bound.down (Nat.le_of_lt (eq.store.ages.lt _
    (List.mem_filter.mp mv).1))
  have L:atReg B.env .outer (name i):=by simp [B,A,atReg,WordRAM.bind,decode (nat_fits oi)]
  have R:atReg B.env .inner (name v):=by simp [B,atReg,WordRAM.bind,decode (nat_fits ov)]
  have E:Equipped x j B name tag mapping c top m r w (grand u) V saved :=
    ⟨eq.preserved,eq.store,eq.slot,eq.one,eq.minus,⟨eq.args.terms,eq.args.blocks,eq.args.width⟩,eq.safe⟩
  obtain ⟨X,z,run,steady,stored,ev,result⟩:=
    E.store.ordering mi mv L R E.one E.minus E.args.terms.small
  let Y:=B.save true X
  have e₂:WordRAM.Native.Tick C I prog ⟨next (next σ),B⟩ (.step ⟨next (next (next σ)),Y⟩) 9:=by
    unfold WordRAM.Native.Tick
    simp only [a2];exact .execute run
  have branch:=Do.branch (C:=C) (I:=I) (σ:=next (next (next σ))) (H:=Y)
    (target:=target) Eval.zero ev
  unfold WordRAM.Native.chosen at branch
  have flip:z≤0 ↔ grade (grand u) (tag i)≤grade (grand u) (tag v):=result.symm
  simp [flip] at branch
  refine ⟨Y,_,.more e₀ (.more e₁ (.more e₂ (.one (p:=1+11+4) ?_))),
    ⟨E.preserved.trans steady,stored,E.slot,E.one,E.minus,E.args,E.safe⟩,by omega⟩
  unfold WordRAM.Native.Tick
  simp only [a3]
  exact branch

#print axioms short_run
end Foreign
end WordAudit
