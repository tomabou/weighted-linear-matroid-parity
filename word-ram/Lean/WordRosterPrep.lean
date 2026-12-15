import WordRosterFull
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

variable {send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

open ParityLayout (dr dc)
open WordOrbit.Packed (Dense renew)

variable {c : Cursor sc u}

open Codegen (Billable)
open Flat (atAxis)
variable {d p q l : Nat} {e a₀ a₁ : Expr} {xs ys : List Nat} {f : Nat→Nat} {pick : Nat→Bool}



open Carry.Switch.Residual (Dues)
variable {N : Nat}



open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}

def prepare : List Code:=[
  .compute false .old (.add (.reg .ti) (.reg .ti)),
  .compute false .ti (.reg .hit),
  .compute false .tj (.add (.reg .old) (.mul (.reg .scale) (.reg .hit))),
  .compute false .inner (read0 9)]

structure Cold (file : File b) (H : Harvest F P) (u : Input F P) : Prop extends Const file.env where
  rank : atReg file.env .hit u.m
  lanes : atReg file.env .ti (grand u)
  cuts : get file.main .gram 5 0 9 = H.ledger.cs.length
  room : Small b (2*span u+2*H.ledger.cs.length+1)

theorem realCount (a : H.Contact sc u) : H.board.B.length=u.m := by
  change H.front.desk.shelf.B.length=u.m
  simpa [Input.rows] using a.phase.base.armed.ready.table.real.1

theorem prep (front tail : List Code) (room : Small b (front.length+3))
    (a : Cold file H u) (r : H.Contact sc u) :
    ∃g,Run C I (front++prepare++tail)
      (atPC σ file front.length) (.step (atPC σ g (front.length+4))) 49 ∧
      g.main=file.main ∧ g.aux=file.aux ∧ g.env .hit=file.env .hit ∧ Registers g.env H u := by
  let pr:=front++prepare++tail
  have ent (k : Nat) (l : k<4):=WordBootCell.embedded front prepare tail k l
  let A:=save file .old (span u)
  let B:=save A .ti u.m
  let D:=save B .tj H.board.N.length
  let E:=save D .inner H.ledger.cs.length
  have eq:=totalColumns u r.phase.even
  have len:=(listAt r).1
  have m:=realCount r
  have ss:=a.room.down (show span u≤2*span u+2*H.ledger.cs.length+1 by omega)
  have sn:=a.room.down (show H.board.N.length≤2*span u+2*H.ledger.cs.length+1 by omega)
  have sk:=a.room.down (show H.ledger.cs.length≤2*span u+2*H.ledger.cs.length+1 by omega)
  have ev : Eval file.main file.env (.add (.reg .ti) (.reg .ti)) (span u) 3:=by
    rw [show ((span u):Int)=grand u+(grand u:Int) by omega]
    exact .add (var_read a.lanes) (var_read a.lanes) (ss.down (by omega))
  have k₀:=compAt (C:=C) (I:=I) (σ:=σ) (H:=file) (r:=.old) (pr:=pr)
    (room.down (show front.length+0≤front.length+3 by omega)) (ent 0 (by decide)) ev (nat_fits ss)
  have k₁:=compAt (C:=C) (I:=I) (σ:=σ) (H:=A) (r:=.ti) (pr:=pr)
    (room.down (show front.length+1≤front.length+3 by omega)) (ent 1 (by decide))
    (var_read (show atReg A.env .hit u.m from a.rank)) a.rank.fit
  have last : atReg B.env .old (span u):=ownEnv file .old (nat_fits ss)
  have sub : Eval B.main B.env (.add (.reg .old) (.mul (.reg .scale) (.reg .hit)))
      H.board.N.length 5:=by
    rw [show (H.board.N.length:Int)=(span u:Int)+ -1*(u.m:Int) by omega]
    exact .add (var_read last) (.mul (var_read (show atReg B.env .scale (-1) from a.neg))
      (var_read (show atReg B.env .hit u.m from a.rank)) (ss.down (by omega))) (ss.down (by omega))
  have k₂:=compAt (C:=C) (I:=I) (σ:=σ) (H:=B) (r:=.tj) (pr:=pr)
    (room.down (show front.length+2≤front.length+3 by omega)) (ent 2 (by decide)) sub (nat_fits sn)
  have c : Const D.env:=⟨a.one,a.neg,a.space⟩
  have rd : Eval D.main D.env (read0 9) H.ledger.cs.length 32:=by
    rw [←a.cuts]
    exact .load (c.literal _ (by decide)) zero_read (c.literal _ (by decide))
  have k₃:=compAt (C:=C) (I:=I) (σ:=σ) (H:=D) (r:=.inner) (pr:=pr)
    room (ent 3 (by decide)) rd (nat_fits sk)
  refine ⟨E,.more k₀ (.more k₁ (.more k₂ (.one k₃))),rfl,rfl,rfl,⟨a.one,a.neg,a.space⟩,?_,
    ownEnv B .tj (nat_fits sn),ownEnv D .inner (nat_fits sk),last,a.room⟩
  rw [m];exact ownEnv A .ti a.rank.fit

#print axioms prep

end Roster
end Salary
end WordRAM.Native.Low32

