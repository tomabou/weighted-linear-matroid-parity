import WordFieldRosterSignal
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






namespace Roster.Journal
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



variable {g z' : Mem b} {e₀ e₁ : Expr} {k' : Nat}

open WordOrbit.Stamp (Patch Birth rest charge)
variable {W : Books P} {loss : Option Nat} {gate : Option (Birth F P)}

open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
open WordBootAuxCPU (atPC)
variable {f₀ : Nat} {C : Codec F f₀} {I : InputROM b f₀} {σ : Ordinary.State b f₀}
    {file : File b} {prog : List Code} {pc : Nat}
open PortBill (physical)
open WordRelative.Source (Reach)
open Chrono Chrono.Tint ParityUnits
variable {tick : WordAudit.Tick F P} {rel : Bool}
variable {mode : Mode}

theorem setup (front tail : List Code) (space : Small b (front.length+4))
    (large : Small b 66) (key : Keyed σ N loss rel) (s : Signal file.main N x bill mode)
    (born : gate.isSome=Stamp.added x bill) :
    ∃B k,Run C I (front++mount rel mode++tail) (atPC σ file front.length)
      (.step (atPC σ B (front.length+5))) k ∧ k≤16+300*N ∧
      B.main=file.main ∧ B.aux=file.aux ∧ Settings B.env N loss gate ∧
      ∀r,r≠.labels → r ≠ .scale → r ≠ .terms → r ≠ .old → r ≠ .blk→B.env r=file.env r := by
  let A:=save file .labels 1
  let B:=save A .scale (-1)
  let Q:=save B .terms N
  let L:=save Q .old (except loss)
  let Y:=save L .blk (Stamp.charge gate)
  let pr:=front++mount rel mode++tail
  have entry (i : Nat) (m : i<5):=WordBootCell.embedded front (mount rel mode) tail i m
  have one : Fits b 1:=large.down (show 1≤66 by decide)
  have neg : Fits b (-1):=large.down (show 1≤66 by decide)
  have size:Small b N:=by rw [←key.size];exact (σ.ix _).isLt
  have a:=WordBootWeightInit.litAt (H:=file) (σ:=σ) (C:=C) (I:=I) (pr:=pr) (dst:=.labels)
    (space.down (show front.length+0≤front.length+4 by omega)) (entry 0 (by decide)) one
  have b₁:=WordBootWeightInit.litAt (H:=A) (σ:=σ) (C:=C) (I:=I) (pr:=pr) (dst:=.scale)
    (space.down (show front.length+1≤front.length+4 by omega)) (entry 1 (by decide)) neg
  have c:=WordBootGate.captureAt (H:=B) (σ:=σ) (C:=C) (I:=I) (pr:=pr) (dst:=.terms)
    (a:=.reg 19) (space.down (show front.length+2≤front.length+4 by omega)) (entry 2 (by decide))
  rw [show labelAt σ (.reg 19)=N from key.size] at c
  have init : Const Q.env:=⟨ownEnv file .labels one,ownEnv A .scale neg,large⟩
  obtain ⟨m,d,lim,old⟩:=keyAt (C:=C) (I:=I) (prog:=pr) (file:=Q) key
    (entry 3 (by decide)) (space.down (by omega)) init
  have after : Const L.env:=⟨init.one,init.neg,large⟩
  have len : atReg L.env .terms N:=ownEnv B .terms (nat_fits size)
  have sig:Signal L.main N x bill mode:=s
  obtain ⟨n,q,cap⟩:=sig.read after len
  rw [←born] at q
  have lim' : Small b (Stamp.charge gate):=large.down (by unfold Stamp.charge;cases gate.isSome<;>decide)
  have e:=compAt (C:=C) (I:=I) (H:=L) (σ:=σ) (pr:=pr) (r:=.blk)
    space (entry 4 (by decide)) q (nat_fits lim')
  refine ⟨Y,_,.more a (.more b₁ (.more c (.more d (.one e)))),by omega,rfl,rfl,
    ⟨⟨after.one,after.neg,large⟩,len,old,ownEnv L .blk (nat_fits lim')⟩,?_⟩
  intro i a b c d e
  simp only [Y,L,Q,B,A,save,bind,ite_eq_right a,ite_eq_right b,ite_eq_right c,
    ite_eq_right d,ite_eq_right e]

def routed (rel : Bool) (mode : Mode):=mount rel mode++moduleCode

theorem assigned (front tail : List Code) (space : Small b (front.length+8))
    (large : Small b 66) (key : Keyed σ (physical u.n) (tick.key.map Prod.fst) rel)
    (s : Signal file.main (physical u.n) x bill mode) (step : Debit a D y E bill)
    (tr : Tracked u x D) (legal : u.Legal) (reach : Reach T sc u x)
    (p : Placed file.main x) (ready : WordAudit.Issued u x bill D E tick) :
    ∃z fee gate, Run C I (front++routed rel mode++tail) (atPC σ file front.length)
      (.step (atPC σ z (front.length+9))) fee ∧ fee≤426*physical u.n ∧
      Stamp.Authorized u x y D E bill (tick.key.map Prod.fst) gate ∧
      Shield file.main z.main ∧ Placed z.main y ∧ z.aux=file.aux ∧
      Settings z.env (physical u.n) (tick.key.map Prod.fst) gate ∧
      atReg z.env .ti (if gate.isSome then Chrono.slot x.book (tick.key.map Prod.fst) else 0 : Nat) ∧
      ∀r,r≠.labels → r ≠ .scale → r ≠ .terms → r ≠ .old → r ≠ .blk → r ≠ .inner → r ≠ .ti→z.env r=file.env r := by
  obtain ⟨gate,auth⟩:=Stamp.assigned step ready
  obtain ⟨A,k,run,lim,m,aux,t,keep⟩:=setup (C:=C) (I:=I) front (moduleCode++tail)
    (space.down (by omega)) large key s auth.2.2.1
  have whereAt : Placed A.main x:=by rw [m];exact p
  have l : (front++mount rel mode).length=front.length+5:=by simp [mount]
  obtain ⟨out,q,r,cost,v,w,e,slot,f⟩:=issue (σ:=σ) (C:=C) (I:=I) (front++mount rel mode) tail
    (space.down (by rw [l])) step tr legal reach whereAt auth.1 t
  rw [l] at r
  rw [m] at v
  simp only [routed,List.append_assoc] at r run ⊢
  obtain ⟨pos,hi,_⟩:=WordAudit.sizes legal
  refine ⟨_,_,_,run.append r,by omega,auth,v,w,e.trans aux,?_,slot,?_⟩
  · have trn {j : Reg} {z : Int} (a : atReg A.env j z) (n : j≠.inner) (g : j≠.ti) :
        atReg out.env j z:=by unfold atReg;rw [f _ n g];exact a
    exact ⟨⟨trn t.one (by decide) (by decide),trn t.neg (by decide) (by decide),large⟩,
      trn t.width (by decide) (by decide),trn t.lossAt (by decide) (by decide),
      trn t.flag (by decide) (by decide)⟩
  exact fun i a b c d e n j=>(f _ n j).trans (keep i a b c d e)

#print axioms assigned
end Roster.Journal
end Salary
end WordRAM.Native.Low32
