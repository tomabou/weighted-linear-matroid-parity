import WordFieldRosterMax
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

def launch : List Code := [.execute false cursor,.compute false .ti selected]
def moduleCode := launch++advance

structure Settings (ρ : Env b) (N : Nat) (loss : Option Nat) (gate : Option (Birth F P)) :
    Prop extends Const ρ where
  width : atReg ρ .terms N
  lossAt : atReg ρ .old (except loss)
  flag : atReg ρ .blk (Stamp.charge gate)

theorem Panel.three (z : Panel h g 3) (a : Const ρ) (src : State h B L xs) :
    State g B L xs :=
  ⟨z.keep a (by decide) (by decide) src.left,z.keep a (by decide) (by decide) src.right,
   z.keep a (by decide) (by decide) src.keys,
   (z.data 5 (a.space.down (by decide)) 0 small_zero (.inl (by decide)) 9).trans src.count⟩

theorem activate (front tail : List Code) (room : Small b (front.length+1))
    (s : Placed file.main x) (a : Settings file.env N loss gate)
    (nd : x.book.cs.Nodup) (cap : Small b x.book.cs.length) (dim : ∀i∈x.book.cs,i<N) :
    ∃A k, Run C I (front++launch++tail) (atPC σ file front.length)
      (.step (atPC σ A (front.length+2))) k ∧ k≤48+87*N+118*x.book.cs.length ∧
        Shield file.main A.main ∧ Placed A.main x ∧ Trigger A.env x.book loss gate ∧
        A.aux=file.aux ∧ ∀r,r≠.ti→A.env r=file.env r := by
  obtain ⟨g,r,frame,map⟩:=stamp a.toConst a.lossAt a.width s cap nd dim
  obtain ⟨k,val,lim⟩:=candidate a.toConst a.width map dim a.flag
  let pr:=front++launch++tail
  let y:={file with main:=g}
  let j:Nat:=if gate.isSome then Chrono.slot x.book loss else 0
  have sz : Small b j:=by
    unfold j
    split
    · exact a.width.small.down (Packed.spare (fun _ m=>dim _ (Stamp.sub _ _ m)))
    exact small_zero
  have enter:=Gather.putMem (C:=C) (I:=I) (σ:=σ) (file:=file) (prog:=pr) (cmd:=cursor)
    (room.down (show front.length+0≤front.length+1 by omega))
    (WordBootCell.embedded front launch tail 0 (by decide)) r
  have write:=compAt (C:=C) (I:=I) (σ:=σ) (H:=y) (pr:=pr) (r:=.ti)
    room (WordBootCell.embedded front launch tail 1 (by decide)) val (nat_fits sz)
  refine ⟨save y .ti j,_,.more enter (.one write),by omega,frame.hide,frame.three a.toConst s,
    ⟨⟨a.one,a.neg,a.space⟩,a.lossAt,a.flag,ownEnv y .ti (nat_fits sz)⟩,rfl,?_⟩
  intro i m
  change bind file.env .ti _ i=_
  simp only [bind,ite_eq_right m]

theorem issue (front tail : List Code) (room : Small b (front.length+3))
    (step : Debit a D y E bill) (tr : Tracked u x D)
    (legal : u.Legal) (reach : Reach T sc u x)
    (s : Placed file.main x) (q : Patch x.book y.book loss gate)
    (arm : Settings file.env (physical u.n) loss gate) :
    ∃out fee,Run C I (front++moduleCode++tail) (atPC σ file front.length)
      (.step (atPC σ out (front.length+4))) fee ∧ fee≤125*physical u.n ∧
      Shield file.main out.main ∧ Placed out.main y ∧ out.aux=file.aux ∧
      atReg out.env .ti (if gate.isSome then Chrono.slot x.book loss else 0 : Nat) ∧
      ∀r,r≠.inner→r≠.ti→out.env r=file.env r := by
  obtain ⟨pos,high,_⟩:=WordAudit.sizes legal
  have bound := WordSize.tickets a tr
  have dim : ∀i∈x.book.cs,i<physical u.n:=fun _ m=>(Stamp.capacity legal reach).2 _ m |>.1
  obtain ⟨A,k,run,lim,m,o,t,b,hold⟩:=activate (C:=C) (I:=I) (σ:=σ) front
    (advance++tail) (room.down (by omega)) s arm a.state.mounted.st.escrow.unique
    (arm.width.small.down (by omega)) dim
  obtain ⟨Y,j,r,le,p,z,e,f⟩:=debit (C:=C) (I:=I) (σ:=σ) (front++launch) tail
    (room.down (by simp [launch])) step tr o (arm.width.small.down (by omega))
    (fun _ m=>arm.width.small.down (dim _ m)) q t
  have l : (front++launch).length=front.length+2:=by simp [launch]
  rw [l] at r
  simp only [moduleCode,List.append_assoc] at run r ⊢
  refine ⟨_,_,run.append r,by omega,m.trans p,z,e.trans b,?_,fun i n q=>(f i n).trans (hold i q)⟩
  unfold atReg
  rw [f .ti (by decide)]
  exact t.head

#print axioms issue
end Roster.Journal
end Salary
end WordRAM.Native.Low32
