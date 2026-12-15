import WordRosterPrep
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

def finish : List Code:=[
  .compute false .tj (.reg .inner),
  .compute false .terms (.add (.reg .old) (.add (.reg .tj) (.reg .tj))),
  .compute false .ti (.add (.reg .terms) (.reg .labels)),
  .compute false .inner (.add (.quot (.reg .old) (lit 2)) (.reg .labels))]

theorem dims (c : Cursor sc u) :
    (Source.after c).book.cs.length=(contactAt c).x.harvest.ledger.cs.length ∧
    span u+2*(Source.after c).book.cs.length=(axes (Source.after c)).length := by
  have r:=(Source.cycle c).1.restart
  have ok : Ready sc u (Source.after c):=(Source.cycle c).2.2.2.2.1
  have p:=(Compact.Indexed.station ok.state.mounted.st ok.state.even).all.length_eq
  rw [Compact.count] at p
  exact ⟨(List.length_map _).trans (count r),p⟩

def Good (ρ : Env b) (u : Input F P) (x : Sheet F P) :=
  Config ρ (span u) x.book.cs.length (axes x).length ∧ RenewWrite.Header ρ (grand u) (axes x).length

theorem place (front tail : List Code) (space : Small b (front.length+3))
    (a : Registers file.env (contactAt c).x.harvest u) :
    ∃g, Run C I (front++finish++tail)
      (atPC σ file front.length) (.step (atPC σ g (front.length+4))) 26 ∧
      g.main=file.main ∧ g.aux=file.aux ∧ g.env .hit=file.env .hit ∧ Good g.env u (Source.after c) := by
  let pr:=front++finish++tail
  have ent (k : Nat) (l : k<4):=WordBootCell.embedded front finish tail k l
  let x:=Source.after c
  let A:=save file .tj x.book.cs.length
  let B:=save A .terms (axes x).length
  let D:=save B .ti ((axes x).length+1:Nat)
  let E:=save D .inner (grand u+1:Nat)
  obtain ⟨cs,dim⟩:=dims c
  have eq:=totalColumns u (Source.cycle c).1.restart.contact.phase.even
  have cap:=a.room
  have sk : atReg file.env .inner x.book.cs.length:=by unfold x;rw [cs];exact a.keys
  have sm : Small b ((axes x).length+1):=cap.down (by unfold x;omega)
  have sp : Small b (grand u+1):=cap.down (by omega)
  have k₀:=compAt (C:=C) (I:=I) (σ:=σ) (H:=file) (r:=.tj) (pr:=pr)
    (space.down (show front.length+0≤front.length+3 by omega)) (ent 0 (by decide)) (var_read sk) sk.fit
  have prev : atReg A.env .tj x.book.cs.length:=ownEnv file .tj sk.fit
  have add : Eval A.main A.env (.add (.reg .old) (.add (.reg .tj) (.reg .tj))) (axes x).length 5:=by
    rw [show ((axes x).length:Int)=span u+((x.book.cs.length:Int)+x.book.cs.length) by unfold x;omega]
    exact .add (var_read (show atReg A.env .old (span u) from a.bound))
      (.add (var_read prev) (var_read prev) (cap.down (by unfold x;omega))) (cap.down (by unfold x;omega))
  have v:=nat_fits (sm.down (Nat.le_succ _))
  have k₁:=compAt (C:=C) (I:=I) (σ:=σ) (H:=A) (r:=.terms) (pr:=pr)
    (space.down (show front.length+1≤front.length+3 by omega)) (ent 1 (by decide)) add v
  have used : atReg B.env .terms (axes x).length:=ownEnv A .terms v
  have inc : Eval B.main B.env (.add (.reg .terms) (.reg .labels)) ((axes x).length+1:Nat) 3:=by
    rw [Int.natCast_add]
    exact .add (var_read used) (var_read (show atReg B.env .labels (1:Nat) from a.one))
      (by rw [←Int.natCast_add];exact nat_fits sm)
  have k₂:=compAt (C:=C) (I:=I) (σ:=σ) (H:=B) (r:=.ti) (pr:=pr)
    (space.down (show front.length+2≤front.length+3 by omega)) (ent 2 (by decide)) inc (nat_fits sm)
  have ready : Const D.env:=⟨a.one,a.neg,a.space⟩
  have half : Eval D.main D.env (.add (.quot (.reg .old) (lit 2)) (.reg .labels)) (grand u+1:Nat) 9:=by
    rw [Int.natCast_add]
    exact .add (.quot (var_read (show atReg D.env .old (span u) from a.bound))
        (ready.literal 2 (by decide)) (by decide) (by omega) (nat_fits (sp.down (Nat.le_succ _))))
      (var_read (show atReg D.env .labels (1:Nat) from a.one)) (by rw [←Int.natCast_add];exact nat_fits sp)
  have k₃:=compAt (C:=C) (I:=I) (σ:=σ) (H:=D) (r:=.inner) (pr:=pr)
    space (ent 3 (by decide)) half (nat_fits sp)
  have ok : Const E.env:=⟨a.one,a.neg,a.space⟩
  exact ⟨E,.more k₀ (.more k₁ (.more k₂ (.one k₃))),rfl,rfl,rfl,
    ⟨ok,a.bound,prev,used,sm,dim⟩,ok,ownEnv B .ti (nat_fits sm),ownEnv D .inner (nat_fits sp)⟩

#print axioms place

end Roster
end Salary
end WordRAM.Native.Low32

