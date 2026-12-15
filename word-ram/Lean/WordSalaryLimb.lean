import WordSalaryOpening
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

open Codegen (Billable)
def diff (j : Nat) : Expr:=.add (Seed.field 0) (.mul (.reg .scale) (Seed.shared j))
def credit : Expr:=.test (.reg .old) .zero (.test (Seed.field 4) .zero
  (.test (Seed.field 3) (.test (diff 1) .zero (.test (diff 2) .zero Seed.stamp)) .zero))
def total : Expr:=.add Seed.entry credit

def limbs (J : Job F P) : Nat→Nat→Int
  | 0 => fun _=>0
  | i+1 => value J i

theorem diff_read (c : Const ρ) (p : Write.Stable old h) (ix : atReg ρ .old (i+1)) (l : j≤2)
    (m : get old .gram 5 (i+1) 0=((i/2 : Nat):Int)) (s : get old .gram 6 0 j=n) :
    Eval h ρ (diff j) (((i/2 : Nat):Int) + -1*n) (14+(1+(16+2*j)+1)+1) := by
  have a:= Seed.fits_get m
  have z:= Seed.fits_get s
  unfold Small at a z
  exact .add (Seed.field_read c p ix (by decide) m)
    (.mul (var_read c.neg) (Seed.shared_read c p (by omega) s)
      (by unfold Fits;omega)) (by unfold Fits;omega)

theorem exact (d : Metadata J old) :
    Write.Exact total old (grand J.u) (span J.u) (limbs J) 512 := by
  constructor
  · intro h ρ i k p c ix atK lt le
    obtain ⟨q,m,u⟩:=d.exact.value p c ix atK lt le
    cases i with
    | zero =>
      have sum:=Eval.add m (Eval.yes (z:=.test (Seed.field 4) .zero
          (.test (Seed.field 3) (.test (diff 1) .zero (.test (diff 2) .zero Seed.stamp)) .zero))
          (var_read ix) zero_read) (c.fits (by simp [Seed.limbAt]))
      exact ⟨_,sum,by omega⟩
    | succ i =>
      have mi : i<span J.u:=lt
      have z:=Billable.exact (zero_read (h:=h) (ρ:=ρ))
      have add:=Billable.branch (var_read ix) z
        (Billable.branch (Seed.field_read c p ix (by decide) (d.swing _ mi)) z
          (Billable.branch (Seed.field_read c p ix (by decide) (d.indirect _ mi))
            (Billable.branch (diff_read c p ix (by decide) (d.coord _ mi) d.top) z
              (Billable.branch (diff_read c p ix (by decide) (d.coord _ mi) d.mate) z
                (Billable.exact (Seed.stamp_read c p atK d)))) z))
      have pay : Billable h ρ credit (if active J i then Seed.bid J k else 0) 204 := by
        convert add using 1
        · rfl
        · unfold active
          repeat' first | split | omega
        · decide
      obtain ⟨t,r,cap⟩:=pay
      exact ⟨_,Eval.add m r (c.fits (by change -66≤value J i k ∧ value J i k≤66; have :=narrow J i k;omega)),by omega⟩
  intro i mi k mk
  cases i with
  | zero=>simp [limbs]
  | succ i=>simp only [limbs];have:=narrow J i k;omega

#print axioms exact

end Opening
end Salary
end WordRAM.Native.Low32

