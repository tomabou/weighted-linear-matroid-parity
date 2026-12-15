import WordSalaryBank
import WordBootBasis
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)




namespace Opening
open SinglePortStart PortPivot
open PortChart (Job)
open Seed (Metadata stamp bid delta edge up down result)
open Seed.Gate.Serial (Retained)
open WordRelative.Source (initialSheet)
variable {J : Job F P} {v₀ : Ctrl F P} {prog : PortChart.Cmd}

open WordBootAuxCPU (atPC)
open WordBootGate (save sameEnv ownEnv)
open WordBootWeightAbs (compAt)
open WordBootWeightInit (litAt)
open WordAudit (blockCount blockWidth)
open Source (Good boot seed)

variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
    {A H : File b} {R W K : Nat} {weights : Nat→Int}

def plan : List Code:=[
  .compute false .hit (.reg .labels),.lit .labels 1,
  .compute false .old (.add (.reg .terms) (.reg .terms)),
  .compute false .ti (.add (.reg .old) (.reg .labels)),
  .compute false .inner (.add (.reg .terms) (.reg .labels)),
  .execute false setup,.compute false .labels (.reg .hit)]

theorem length : plan.length=7:=rfl

theorem bootstrap (front tail : List Code) (room : Small b (front.length+6))
    (even : u.m%2=0) (wide : Small b 66) (fit : Small b (4*grand u+1))
    (ok : Good T sc u (boot T sc u))
    (ready : WordBootBasis.Ready ok weights K H) :
    ∃D q,Run C I (front++plan++tail) (atPC σ H front.length)
        (.step (atPC σ D (front.length+7))) q ∧ q≤23+allowance u ∧
      D.aux=H.aux ∧ Cash.Shield H.main D.main (grand u) (span u+1) ∧
      WordBootBasis.Ready ok weights K D ∧
      Cash.Live sc D.main (grand u) (free u) (seed ok).x (dirAt u) := by
  obtain ⟨input,data,A,st⟩:=ready
  let s := blockCount (grand u)*blockWidth (grand u)+1+grand u
  let B := save H .hit s
  let E := save B .labels 1
  let U := save E .old (span u)
  let V := save U .ti (span u+1:Nat)
  let Y := save V .inner (grand u+1:Nat)
  have ent (i : Nat) (hi : i<7):=WordBootCell.embedded front plan tail i hi
  have addr (i : Nat) (hi : i≤6):=room.down (show front.length+i≤front.length+6 by omega)
  have lim:=PortController.totalColumns u even
  have real:=fit.down (show span u≤4*grand u+1 by omega)
  have endAt:=fit.down (show span u+1≤4*grand u+1 by omega)
  have last:=fit.down (show grand u+1≤4*grand u+1 by omega)
  have t0:=compAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=.hit)
    (addr 0 (by decide)) (ent 0 (by decide)) (var_read st.fit.labels) st.fit.labels.fit
  have t1:=litAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.labels)
    (addr 1 (by decide)) (ent 1 (by decide)) st.fit.one.fit
  have twice : Eval E.main E.env (.add (.reg .terms) (.reg .terms)) (span u) 3:=by
    rw [←lim,Nat.two_mul,Int.natCast_add]
    have row : atReg E.env .terms (grand u):=st.number
    exact .add (var_read row) (var_read row) (by
      rw [←Int.natCast_add,←Nat.two_mul,lim];exact nat_fits real)
  have t2:=compAt (C:=C) (I:=I) (σ:=σ) (H:=E) (r:=.old)
    (addr 2 (by decide)) (ent 2 (by decide)) twice (nat_fits real)
  have reg : atReg U.env .old (span u):=ownEnv E _ (nat_fits real)
  have one : atReg U.env .labels 1:=ownEnv B .labels st.fit.one.fit
  have succ : Eval U.main U.env (.add (.reg .old) (.reg .labels)) (span u+1:Nat) 3:=by
    rw [Int.natCast_add]
    have addend : atReg U.env .labels (1:Nat):=one
    exact .add (var_read reg) (var_read addend) (by rw [←Int.natCast_add];exact nat_fits endAt)
  have t3:=compAt (C:=C) (I:=I) (σ:=σ) (H:=U) (r:=.ti)
    (addr 3 (by decide)) (ent 3 (by decide)) succ (nat_fits endAt)
  have inner : Eval V.main V.env (.add (.reg .terms) (.reg .labels)) (grand u+1:Nat) 3:=by
    rw [Int.natCast_add]
    have row : atReg V.env .terms (grand u):=st.number
    have addend : atReg V.env .labels (1:Nat):=one
    exact .add (var_read row) (var_read addend) (by rw [←Int.natCast_add];exact nat_fits last)
  have t4:=compAt (C:=C) (I:=I) (σ:=σ) (H:=V) (r:=.inner)
    (addr 4 (by decide)) (ent 4 (by decide)) inner (nat_fits last)
  have ti : atReg Y.env .ti (span u+1:Nat):=ownEnv U .ti (nat_fits endAt)
  have h : Offset Y.env (grand u) (span u) (span u+1):=
    ⟨⟨⟨one,st.fit.neg,wide⟩,ti,ownEnv V _ (nat_fits last)⟩,ti,fit.down (by omega)⟩
  obtain ⟨g,q,ev,p,pre,ret,cash,cost⟩:=start h reg input data
  have t5:=Launch.executeAt (C:=C) (I:=I) (σ:=σ) (H:=Y) (l:=false)
    (addr 5 (by decide)) (ent 5 (by decide)) ev
  let Z:=Y.save false g
  let D:=save Z .labels s
  have key : atReg Z.env .hit s:=ownEnv H .hit st.fit.labels.fit
  have t6:=compAt (C:=C) (I:=I) (σ:=σ) (H:=Z) (r:=.labels)
    room (ent 6 (by decide)) (var_read key) key.fit
  refine ⟨D,_,.more t0 (.more t1 (.more t2 (.more t3 (.more t4 (.more t5 (.one t6)))))),
    by omega,rfl,p,⟨pre,ret,{ A with main:=g },?_⟩,cash⟩
  refine ⟨⟨st.table.br,st.table.bw,st.table.aux,?_,st.table.norm,st.table.size⟩,
    ⟨st.fit.blocks,st.fit.width,ownEnv Z _ key.fit,st.fit.one,st.fit.neg,st.fit.room⟩,
    st.out,st.number,rfl,st.filled⟩
  intro l ml
  change get g .digit _ _ _=_
  unfold get
  rw [p.other]
  exact st.table.main _ ml

#print axioms bootstrap

end Opening
end Salary
end WordRAM.Native.Low32

