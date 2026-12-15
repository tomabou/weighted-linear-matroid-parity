import WordRosterHand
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

theorem prepKeep (front tail : List Code) (room : Small b (front.length+3))
    (a : Cold file H u) (r : H.Contact sc u) :
    ∃g,Run C I (front++prepare++tail)
      (atPC σ file front.length) (.step (atPC σ g (front.length+4))) 49 ∧
      g.main=file.main ∧ g.aux=file.aux ∧ g.env .hit=file.env .hit ∧ g.env .width=file.env .width ∧ g.env .blocks=file.env .blocks ∧ Registers g.env H u := by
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
  refine ⟨E,.more k₀ (.more k₁ (.more k₂ (.one k₃))),rfl,rfl,rfl,rfl,rfl,⟨a.one,a.neg,a.space⟩,?_,
    ownEnv B .tj (nat_fits sn),ownEnv D .inner (nat_fits sk),last,a.room⟩
  rw [m];exact ownEnv A .ti a.rank.fit

theorem placeKeep (front tail : List Code) (space : Small b (front.length+3))
    (a : Registers file.env (contactAt c).x.harvest u) :
    ∃g, Run C I (front++finish++tail)
      (atPC σ file front.length) (.step (atPC σ g (front.length+4))) 26 ∧
      g.main=file.main ∧ g.aux=file.aux ∧ g.env .hit=file.env .hit ∧ g.env .width=file.env .width ∧ g.env .blocks=file.env .blocks ∧ Good g.env u (Source.after c) := by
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
  exact ⟨E,.more k₀ (.more k₁ (.more k₂ (.one k₃))),rfl,rfl,rfl,rfl,rfl,
    ⟨ok,a.bound,prev,used,sm,dim⟩,ok,ownEnv B .ti (nat_fits sm),ownEnv D .inner (nat_fits sp)⟩

def stage : List Code := prepare++[.execute false serialize]++finish
theorem stageLength : stage.length=9:=rfl

structure Output (file g : File b) (c : Cursor sc u) (N : Nat) : Prop where
  saved : Same file.main g.main 5 5 3
  aux : g.aux=file.aux
  hit : g.env .hit=file.env .hit
  width : g.env .width=file.env .width
  blocks : g.env .blocks=file.env .blocks
  ready : SourceAt g.main (contactAt c).x.harvest u N
  reuse : Incoming g.main (contactAt c).x.harvest (axes (Source.after c))
  config : Good g.env u (Source.after c)

theorem startup (front tail : List Code) (space : Small b (front.length+8))
    (a : Cold file (contactAt c).x.harvest u) (src : SourceAt file.main (contactAt c).x.harvest u N) :
    ∃g fee,Run C I (front++stage++tail)
      (atPC σ file front.length) (.step (atPC σ g (front.length+9))) fee ∧
      fee≤charge (span u) (contactAt c).x.harvest.ledger.cs.length+76 ∧ Output file g c N := by
  let pr:=front++stage++tail
  let head:=front++prepare++[Code.execute false serialize]
  have len : head.length=front.length+5:=by simp [head,prepare]
  obtain ⟨A,run,am,aa,ah,aw,ab,setup⟩:=prepKeep (C:=C) (I:=I) (σ:=σ)
    front ([Code.execute false serialize]++finish++tail) (space.down (by omega)) a
      (Source.cycle c).1.restart.contact
  have source : SourceAt A.main (contactAt c).x.harvest u N:=by rw [am];exact src
  obtain ⟨Y,q,ev,lim,keep,post,inc⟩:=cursor setup source
  have op:=Gather.putMem (C:=C) (I:=I) (σ:=σ) (file:=A) (prog:=pr) (cmd:=serialize)
    (space.down (show front.length+4≤front.length+8 by omega))
    (WordBootCell.embedded front stage tail 4 (by decide)) ev
  obtain ⟨B,last,bm,ba,bh,bw,bb,ok⟩:=placeKeep (C:=C) (I:=I) (σ:=σ) (file:={A with main:=Y})
    head tail (space.down (by rw [len];omega)) setup
  rw [len] at last
  have em : B.main=Y:=bm
  rw [am] at keep
  rw [←em] at keep post inc
  simp only [pr,head,stage,List.append_assoc] at op run last ⊢
  exact ⟨_,_,run.append (.more op last),by omega,keep,ba.trans aa,bh.trans ah,
    bw.trans aw,bb.trans ab,post,inc,ok⟩

#print axioms startup

end Roster
end Salary
end WordRAM.Native.Low32

