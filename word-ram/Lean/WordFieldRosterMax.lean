import WordFieldRosterFlags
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

def grow := Expr.test (.load .gram (lit 14) (lit 3) (.reg .outer))
    (.add (.reg .inner) .zero) (.add (.reg .outer) (.reg .labels))

def ceiling := Expr.fold .outer .inner (.reg .terms) grow

theorem maximum (a : Const ρ) (len : atReg ρ .terms N)
    (map : Flags h N xs) (bound : ∀i∈xs,i<N) :
    Eval h ρ ceiling (Desk.spare xs) (1+(1+N*45)+2) := by
  have calcAt (j : Nat) (le : j≤N) :
      ∃v:Nat,Iter h ρ .outer .inner grow j v (1+j*45) ∧
        v≤j ∧ v≤Desk.spare xs ∧ ∀i∈xs,i<j→i<v:=by
    induction j with
    | zero=>exact ⟨0,.start,Nat.le_refl _,Nat.zero_le _,fun _ _ l=>False.elim (Nat.not_lt_zero _ l)⟩
    | succ j ih=>
      obtain ⟨v,t,z,m,q⟩:=ih (by omega)
      have small:=len.small.down (show j≤N by omega)
      have fit:=len.small.down (show v≤N by omega)
      let σ:=bind2 ρ .outer .inner j v
      have c : Const σ:=⟨a.one,a.neg,a.space⟩
      have i : atReg σ .outer j:=counter small (by decide)
      have w : atReg σ .inner v:=accumulator (nat_fits fit)
      have rd : Eval h σ (.load .gram (lit 14) (lit 3) (.reg .outer))
          (if j∈xs then 1 else 0) 38:=by
        rw [←map j le]
        exact .load (c.literal _ (by decide)) (c.literal _ (by decide)) (var_read i)
      rw [Nat.succ_mul,←Nat.add_assoc,show 45=42+3 by decide,←Nat.add_assoc]
      by_cases pos : j∈xs
      · rw [ite_eq_left pos] at rd
        have plus : Eval h σ (.add (.reg .outer) (.reg .labels)) (j+1:Nat) 3:=by
          rw [Int.natCast_add]
          exact .add (var_read i) (var_read (show atReg σ .labels (1:Nat) from c.one))
            (by rw [←Int.natCast_add];exact nat_fits (len.small.down le))
        exact ⟨j+1,.step t small (nat_fits fit) (.no rd (by decide) plus),
          Nat.le_refl _,Desk.spareGt pos,fun _ _ e=>e⟩
      rw [ite_eq_right pos] at rd
      have stay : Eval h σ (.add (.reg .inner) .zero) v 3:=by
        have r:=Eval.add (h:=h) (var_read w) zero_read (by simpa using nat_fits fit)
        simpa using r
      refine ⟨v,.step t small (nat_fits fit) (.yes rd stay),by omega,m,?_⟩
      intro i mi li
      have ne : i≠j:=by intro e;subst i;exact pos mi
      exact q _ mi (by omega)
  obtain ⟨v,t,_,le,q⟩:=calcAt N (Nat.le_refl _)
  have hi:=Packed.spare (fun _ m=>q _ m (bound _ m))
  rw [Nat.le_antisymm hi le]
  exact .fold (var_read len) t

def selected := Expr.test (.reg .blk) .zero ceiling

theorem candidate (a : Const ρ) (len : atReg ρ .terms N)
    (map : Flags h N (Stamp.rest w.cs loss)) (bound : ∀i∈w.cs,i<N)
    (flag : atReg ρ .blk (Stamp.charge gate)) :
    ∃k,Eval h ρ selected (if gate.isSome then Chrono.slot w loss else 0 : Nat) k ∧ k≤6+45*N:=by
  unfold Stamp.charge at flag
  cases v : gate.isSome <;>rw [v] at flag
  · exact ⟨_,.yes (var_read flag) zero_read,by omega⟩
  exact ⟨_,.no (i:=1) (var_read flag) (by decide)
    (maximum a len map (fun _ m=>bound _ (Stamp.sub _ _ m))),by omega⟩

#print axioms maximum
#print axioms candidate
end Roster.Journal
end Salary
end WordRAM.Native.Low32
