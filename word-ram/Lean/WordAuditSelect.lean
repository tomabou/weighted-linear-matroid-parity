import WordAuditDeck
import WordAuditPositions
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

namespace Foreign.Select
open WordAudit.Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open WordOrbit.Address (axes)

/-- Complete axis membership and route bits. Neither bit is weighted
or specific to this child inspection; the tip is handled separately. -/
structure Page (x:Sheet F P) (name:Nat→Nat) (top j c:Nat) (h:Mem b) : Prop where
  fits:WordOrbit.Address.Fits x name top
  small:Small b top
  head:x.book.tip j∈axes x
  tip:WordRAM.get h .label c 2 1=name (x.book.tip j)
  member:∀i∈axes x,WordRAM.get h .label (name i) 5 c=bit (x.book.sets j i)
  route:∀i∈axes x,WordRAM.get h .coeff (name i) 5 c=bit (decide (i∈x.routes j))

structure Regs (ρ:Env b) (c:Nat) : Prop where
  child:atReg ρ .dig c
  one:atReg ρ .scale (1:Nat)
  two:atReg ρ .terms (2:Nat)
  five:atReg ρ .seen (5:Nat)
  minus:atReg ρ .old (-1)

def checkTip : Expr :=
  .add (.reg .outer) (.mul (.reg .old) (.load .label (.reg .dig) (.reg .terms) (.reg .scale)))

def check : Expr :=
  .mul (.load .label (.reg .outer) (.reg .seen) (.reg .dig))
    (.test checkTip (.reg .scale) (.load .coeff (.reg .outer) (.reg .seen) (.reg .dig)))

def active (x:Sheet F P) (j i:Nat) := x.book.sets j i && decide (i=x.book.tip j ∨ i∈x.routes j)

theorem reads (h:Page x name top j c mem) (s:Regs ρ c) (live:i∈axes x)
    (present:atReg ρ .outer (name i)) :
    ∃t,Eval mem ρ check (bit (active x j i)) t ∧ t≤18 := by
  let tip:=x.book.tip j
  have si:Small b (name i):=h.small.down (Nat.le_of_lt (h.fits.lt _ live))
  have st:Small b (name tip):=h.small.down (Nat.le_of_lt (h.fits.lt _ h.head))
  have anchor:Eval mem ρ (.load .label (.reg .dig) (.reg .terms) (.reg .scale)) (name tip) 4:=by
    unfold tip
    rw [←h.tip]
    exact .load (var_read s.child) (var_read s.two) (var_read s.one)
  have dv:Eval mem ρ checkTip ((name i:Int) + -1*name tip) 8:=
    .add (var_read present) (.mul (var_read s.minus) anchor (by unfold Fits;unfold Small at st;omega))
      (by unfold Fits;unfold Small at si st;omega)
  have first:Eval mem ρ (.load .label (.reg .outer) (.reg .seen) (.reg .dig))
      (bit (x.book.sets j i)) 4:=by
    rw [←h.member _ live]
    exact .load (var_read present) (var_read s.five) (var_read s.child)
  have other:Eval mem ρ (.load .coeff (.reg .outer) (.reg .seen) (.reg .dig))
      (bit (decide (i∈x.routes j))) 4:=by
    rw [←h.route _ live]
    exact .load (var_read present) (var_read s.five) (var_read s.child)
  have ok:Fits b (bit (active x j i)):=by unfold bit;split;exact s.one.fit;exact fits_zero
  by_cases eq:i=x.book.tip j
  · have z:(name i:Int) + -1*name tip=0:=by unfold tip;rw [eq];omega
    rw [z] at dv
    have t:bit (active x j i)=bit (x.book.sets j i)*(1:Nat):=by simp [active,eq]
    rw [t] at ok ⊢
    exact ⟨_,.mul first (.yes dv (var_read s.one)) ok,by decide⟩
  have ne:name i≠name tip:=fun e=>eq (h.fits.inj _ live _ h.head e)
  have nz:(name i:Int)+ -1*name tip≠0:=by omega
  have t:bit (active x j i)=bit (x.book.sets j i)*bit (decide (i∈x.routes j)):=by
    cases e:x.book.sets j i <;> simp [bit,active,eq,e]
  rw [t] at ok ⊢
  exact ⟨_,.mul first (.no dv nz other) ok,by decide⟩

def loop (pc stop:Nat) : List Code :=
  [.ordinary (.le (.reg 9) (.reg 6) stop),
    .capture .outer (.ptr 6),.branch .zero check (pc+7)] ++
  Merge.store 6 pc ++ [.ordinary (.inc (.reg 6) (.reg 6)),.ordinary (.jump pc)]

def selectAt (H:File b) (i:Nat) := {H with env:=WordRAM.bind H.env .outer i}

theorem judge (L:Lines b pc (loop pc stop) prog) (atPc:σ.pc.val=pc)
    (h:Page x name top j c H.aux) (s:Regs H.env c) (live:i∈axes x)
    (more:index σ 6<index σ 9) (li:labelAt σ (.ptr 6)=name i) :
    ∃cost,Run C I prog ⟨σ,H⟩
      (.step ⟨go σ (if active x j i then pc+3 else pc+7),selectAt H (name i)⟩) cost ∧
      cost≤27 := by
  have cap:Small b (pc+9):=L.cap
  let Y:=selectAt H (name i)
  have si:Small b (name i):=h.small.down (Nat.le_of_lt (h.fits.lt _ live))
  have keep:Regs Y.env c:=⟨s.child,s.one,s.two,s.five,s.minus⟩
  have row:atReg Y.env .outer (name i):=by simp [Y,selectAt,atReg,WordRAM.bind,decode (nat_fits si)]
  obtain ⟨n,ev,fee⟩:=reads h keep live row
  let a:=next σ
  let t:=next a
  have p1:a.pc.val=pc+1:=nextpc atPc (cap.down (by omega))
  have p2:t.pc.val=pc+2:=nextpc p1 (cap.down (by omega))
  have p3:(next t).pc.val=pc+3:=nextpc p2 (cap.down (by omega))
  have a0:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨a,H⟩) 1:=by
    refine L.issue (i:=0) (op:=.le (.reg 9) (.reg 6) stop) (show 0<9 by decide) atPc rfl ?_
    change Next.step (if index σ 9≤index σ 6 then _ else _)=_
    rw [ite_eq_right (Nat.not_le_of_gt more)]
  have a1:WordRAM.Native.Tick C I prog ⟨a,H⟩ (.step ⟨t,Y⟩) 3:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p1,L.line _ (show 1<9 by decide)]
    have b:=Do.capture (C:=C) (I:=I) (σ:=a) (H:=H) .outer (.ptr 6)
    rw [show labelAt a (.ptr 6)=name i from li] at b
    exact b
  refine ⟨_,.more a0 (.more a1 (.one (p:=1+n+4) ?_)),by omega⟩
  unfold WordRAM.Native.Tick WordRAM.Native.fetch
  rw [p2,L.line _ (show 2<9 by decide)]
  have act:=Do.branch (C:=C) (I:=I) (σ:=t) (H:=Y) (target:=pc+7) Eval.zero ev
  have anchor:next t=go σ (pc+3):=stepEq p3 rfl rfl rfl
  unfold WordRAM.Native.chosen bit at act
  rw [anchor] at act
  cases e:active x j i <;> rw [e] at act <;> exact act


theorem store_ready (L:Lines b pc (loop pc stop) prog)
    (cap:10<index σ 8) :
    Run C I prog ⟨go σ (pc+3),H⟩ (.step ⟨pushed σ 6 pc,H⟩) 4 := by
  have lim:Small b (pc+9):=L.cap
  have sub:Lines b (pc+3) (Merge.store 6 pc) prog:=by
    constructor
    · exact lim.down (show pc+3+4≤pc+9 by omega)
    intro i hi
    change i<4 at hi
    rw [Nat.add_assoc,L.line _ (show 3+i<9 by omega)]
    have a:i=0 ∨ i=1 ∨ i=2 ∨ i=3:=by omega
    rcases a with rfl|rfl|rfl|rfl <;> rfl
  have start:(go σ (pc+3)).pc.val=pc+3:=idx_eq (lim.down (by omega))
  have run:=write_run (C:=C) (I:=I) (H:=H) (σ:=go σ (pc+3)) sub start cap (.inl rfl)
  have eq:pushed (go σ (pc+3)) 6 pc=pushed σ 6 pc:=rfl
  rw [eq] at run
  exact run

def omitOne (σ:State b f) (pc:Nat) := go (set σ 6 (index σ 6+1)) pc

theorem omit_ready (L:Lines b pc (loop pc stop) prog) :
    Run C I prog ⟨go σ (pc+7),H⟩ (.step ⟨omitOne σ pc,H⟩) 2 := by
  have lim:Small b (pc+9):=L.cap
  let a:=go σ (pc+7)
  let t:=set a 6 (index σ 6+1)
  have p7:a.pc.val=pc+7:=idx_eq (lim.down (by omega))
  have p8:t.pc.val=pc+8:=setpc p7 (lim.down (by omega))
  have eq:omitOne σ pc=go t pc:=rfl
  rw [eq]
  exact .more (L.issue (i:=7) (op:=.inc (.reg 6) (.reg 6)) (τ:=t)
      (show 7<9 by decide) p7 rfl rfl)
      (.one (L.issue (i:=8) (op:=.jump pc) (show 8<9 by decide) p8 rfl rfl))

structure StableFile (H Y:File b) : Prop where
  main:Y.main=H.main
  aux:Y.aux=H.aux
  survives:∀r,r≠.outer→Y.env r=H.env r

theorem StableFile.thenSelect {Y:File b} {i:Nat} (v:StableFile (selectAt H i) Y) :
    StableFile H Y:=by
  refine ⟨v.main,v.aux,fun r ne=>?_⟩
  rw [v.survives r ne]
  simp only [selectAt,WordRAM.bind,ite_eq_right ne]

#print axioms judge
end Foreign.Select
end WordAudit
