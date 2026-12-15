import WordFieldRosterSides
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

abbrev Placed (h : Mem b) (x : Sheet F P) := State h x.line.desk.shelf.B x.line.desk.shelf.N x.book.cs

theorem supply (p : Placed h x) (hi : ∀i∈axes x,i<N)
    (live : Chrono.Index h N x.book) (dues : Dues h x.harvest u) :
    SourceAt h x.harvest u N := ⟨p.left,p.right,p.keys,hi,live,dues⟩

theorem cold (p : Placed file.main x) (a : Const file.env) (m : atReg file.env .hit u.m)
    (g : atReg file.env .ti (grand u)) (sz : Small b (8*grand u+1)) (ok : Ready sc u x)
    (tr : Tracked u x D) : Cold file x.harvest u := by
  have len:=WordSize.tickets ok tr
  have eq:=totalColumns u ok.state.even
  exact ⟨a,m,g,p.count,sz.down (show 2*span u+2*x.book.cs.length+1≤8*grand u+1 by omega)⟩

theorem bootstrap (c : Const file.env)
    (fi : Flat.Index file.main x.book (axes x) Ingest.dir r)
    (sz : Small b r) (room : Small b (6*grand u))
    (ok : Ready sc u x) (tr : Tracked u x D)
    (eq : x.book.cs=List.range x.book.cs.length)
    (rows : atReg file.env .ti x.line.desk.shelf.B.length)
    (cols : atReg file.env .tj x.line.desk.shelf.N.length)
    (off : atReg file.env .blk x.line.desk.shelf.rows.length)
    (cuts : atReg file.env .inner x.book.cs.length)
    (entry : prog.getD pc (.ordinary .abort) = .execute false prepare) (space : Small b pc) :
    ∃g fee, Run C I prog (atPC σ file pc) (.step (atPC σ {file with main:=g} (pc+1))) fee ∧
      fee≤51+480*grand u ∧ Shield file.main g ∧ Placed g x := by
  have len:=WordSize.tickets ok tr
  have n : (axes x).length=2*(grand u+x.book.cs.length):=
    RoundState.countAxes ok.state.mounted.st ok.state.even
  simp only [axes,Shelf.axes,Shelf.rows,Shelf.cols,List.length_append] at n
  obtain ⟨g,k,v,r,s,t⟩:=start c fi sz (room.down (by omega)) rows cols off cuts
  rw [←eq] at t
  exact ⟨_,_,.one (Gather.putMem space entry v),by omega,s,t⟩

structure Trigger (ρ : Env b) (w : Books P) (loss : Option Nat) (gate : Option (Birth F P)) :
    Prop extends Const ρ where
  lossAt : atReg ρ .old (except loss)
  flag : atReg ρ .blk (Stamp.charge gate)
  head : atReg ρ .ti (if gate.isSome then Chrono.slot w loss else 0 : Nat)

def advance : List Code := [.compute false .inner (read0 9),.execute false edit]

theorem debit (front tail : List Code) (room : Small b (front.length+1))
    (step : Debit a D y E bill) (tr : Tracked u x D)
    (s : Placed file.main x) (bound : Small b (2*grand u+1))
    (keys : ∀i∈x.book.cs,Small b (i+1)) (q : Patch x.book y.book loss gate)
    (arm : Trigger file.env x.book loss gate) :
    ∃out fee,Run C I (front++advance++tail) (atPC σ file front.length)
      (.step (atPC σ out (front.length+2))) fee ∧ fee≤314+570*grand u ∧
      Shield file.main out.main ∧ Placed out.main y ∧ out.aux=file.aux ∧
      ∀r,r≠.inner→out.env r=file.env r := by
  have len:=WordSize.tickets a tr
  let A:=save file .inner x.book.cs.length
  let pr:=front++advance++tail
  have c:=arm.toConst
  have val : Eval file.main file.env (read0 9) x.book.cs.length 32:=by
    rw [←s.count];exact .load (c.literal _ (by decide)) zero_read (c.literal _ (by decide))
  have cap:=bound.down (show x.book.cs.length≤2*grand u+1 by omega)
  have run:=compAt (C:=C) (I:=I) (σ:=σ) (H:=file) (r:=.inner) (pr:=pr)
      (room.down (show front.length+0≤front.length+1 by omega))
      (WordBootCell.embedded front advance tail 0 (by decide)) val (nat_fits cap)
  have inp : Inputs A.env x.book loss gate:=⟨⟨c.one,c.neg,c.space⟩,ownEnv file .inner (nat_fits cap),
    arm.lossAt,arm.flag,arm.head,bound.down (by omega),keys⟩
  obtain ⟨g,k,v,r,z,o⟩:=update inp q s a.state.mounted.st.escrow.unique
  have put:=Gather.putMem (C:=C) (I:=I) (σ:=σ) (file:=A) (prog:=pr) (cmd:=edit)
    room (WordBootCell.embedded front advance tail 1 (by decide)) v
  have eq:=stable step
  have b := congrArg Prod.fst eq
  have n := congrArg Prod.snd eq
  refine ⟨_,_,.more run (.one put),by omega,z,?_,rfl,?_⟩
  · change Placed g y
    unfold Placed
    simp only [bases] at b n
    rw [b,n];exact o
  intro i m
  change bind file.env .inner _ i=_
  simp only [bind,ite_eq_right m]

#print axioms debit
#print axioms bootstrap
#print axioms supply
end Roster.Journal
end Salary
end WordRAM.Native.Low32
