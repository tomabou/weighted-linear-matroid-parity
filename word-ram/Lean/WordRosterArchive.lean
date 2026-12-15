import WordRosterCost
import WordRollBatch
import WordRepackRenew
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

open Carry.Switch.Residual (complete reviveMore)
variable {dir : Nat→Nat}
open WordGram
open Repack.Active (sources)
variable {M : Nat→Int} {V : Store} {D₀ : Nat→Nat} {L₀ : Nat→Nat→Int}
  {dec : Coord→Option Nat} {R width K : Nat} {G A out : File b}

def archiveSlot (j : Nat) (q : Reg) := Cmd.store .gram (lit 14) .zero (lit j) (.reg q)
def archive := Cmd.both (archiveSlot 1 .inner) (.both (archiveSlot 2 .tj) (archiveSlot 3 .terms))

structure Saved (old h : Mem b) : Prop where
  pages : ∀p, Small b p → p≠14 → ∀i j,get h .gram p i j=get old .gram p i j
  digit : h .digit=old .digit

theorem Saved.step (k₀ : Saved old h) (v : Int) : Saved old (put h .gram 14 0 j v) := by
  constructor
  · intro p sp ne i l
    rw [←k₀.pages p sp ne i l];simp [get,put,idx_eq sp,ne]
  rw [←k₀.digit];rfl

theorem Saved.id : Saved h h:=⟨fun _ _ _ _ _=>rfl,rfl⟩

structure Archive (h : Mem b) (a : Harvest F P) (u : Input F P) : Prop where
  width : get h .gram 14 0 1=(grand u+1:Nat)
  cuts : get h .gram 14 0 2=(reserve a.board).cs.length
  size : get h .gram 14 0 3=Carry.remaining a u

theorem archived (g : Good ρ u (Source.after c)) (old : Mem b) :
    ∃h,Exec old ρ archive h 111 ∧ Saved old h ∧ Archive h (contactAt c).x.harvest u := by
  have a:=g.1.toConst
  have recd (j : Nat) (le : j≤3) (h : Mem b) (r : Reg) {v : Int} (reg : atReg ρ r v) :
      Exec h ρ (archiveSlot j r) (put h .gram 14 0 j v) (29+1+(1+2*j)+1+1):=
    .store (a.literal 14 (by decide)) zero_read (a.literal j (by omega)) (var_read reg)
  have t₁:=recd 1 (by decide) old _ g.2.width
  have t₂:=recd 2 (by decide) (put old .gram 14 0 1 (grand u+1:Nat)) _ g.1.cuts
  have t₃:=recd 3 (by decide)
    (put (put old .gram 14 0 1 (grand u+1:Nat)) .gram 14 0 2 (Source.after c).book.cs.length) _ g.1.count
  refine ⟨_,.both t₁ (.both t₂ t₃),((Saved.id.step _).step _).step _,?_⟩
  have eq : (Source.after c).book.cs.length=(reserve (contactAt c).x.harvest.board).cs.length:=List.length_map _
  have f₁:=g.2.width.fit
  have f₂:=g.1.cuts.fit
  have f₃:=g.1.count.fit
  have sj (j : Nat) (le : j≤14):=a.space.down (show j≤66 by omega)
  have s1:=sj 1 (by decide);have s2:=sj 2 (by decide);have s3:=sj 3 (by decide);have s4:=sj 14 (by decide)
  constructor <;>simp [get,put,idx_eq s1,idx_eq s2,idx_eq s3,idx_eq s4,idx_eq small_zero,
    WordRAM.decode f₁,WordRAM.decode f₂,WordRAM.decode f₃,Carry.lengths]
  rw [eq]

#print axioms archived

end Roster
end Salary
end WordRAM.Native.Low32

