import WordSalarySign
import WordSalaryFuse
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





namespace Carry.Switch
open Ingest (Same bit)

open PortEpoch.Physical.Sparse (reals)
open WordBootAuxCPU (atPC)

variable {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
    {file : File b} {prog : List Code} {pc p R w a d K : Nat}
    {V : Store} {M : Nat→Int}


open Consult.Roster (Common Slots)
open WordFredman (Cell)
open Gather (Setup desc)
open WordBootGate (save ownEnv)
open WordBootWeightAbs (compAt)
variable {en : Enabled T sc u x} {Q : Slots} {owner : Cell→Nat}
  {ot : Nat→Int} {role : ParityGuard.Role}

namespace Residual

open Ingest (Config Incoming)
open RenewWrite (Header)
variable {H : Harvest F P}

structure Dues (h : Mem b) (H : Harvest F P) (u : Input F P) : Prop where
  flip : ∀i<span u,get h .gram 11 i 0=bit (turns H i)
  signed : ∀l<grand u,get h .gram 6 (2*l+1) 2=amount H u l

def complete : Cmd:=.both (column 0 .zero) (.both fields (.both (column 1 (signOf 0)) clear))
def fee (n m : Nat) := (4+n*22)+((4+m*55)+((4+n*51)+23))

theorem close (a : Config ρ (span u) (reserve H.board).cs.length t)
    (even : u.m%2=0) (f : Dues old H u) :
    ∃h,Exec old ρ complete h (fee (span u) (reserve H.board).cs.length) ∧
      Same old h 6 0 3 ∧ Controls h H u := by
  obtain ⟨g,e,sg,ok⟩:=load (old:=old) a (fun _=>0) 0 (by decide) .zero 1
    (fun _ _ _ _=>⟨.zero,fits_zero⟩)
  obtain ⟨g₁,e₁,s₁,m⟩:=fieldsAt a ok
  have s:=sg.after s₁
  obtain ⟨g₂,e₂,s₂,m₂⟩:=load (old:=g₁) a (polarity H) 1 (by decide) (signOf 0) 28 (by
    intro i mi y r
    have sc : Const (bind ρ .outer i) := ⟨a.one,a.neg,a.space⟩
    have si : atReg (bind ρ .outer i) .outer i :=one_bound (a.spanReg.small.down (by omega))
    have flip:=(s.gr 11 (a.space.down (by decide)) i 0 small_zero (.inl (by decide))).trans (f.flip i mi)
    exact ⟨signed sc si (by decide) r flip,sc.fits (by unfold polarity;split <;>decide)⟩)
  let y:=put g₂ .gram 6 (span u+1) 2 0
  have sz:=a.room.down (show span u+1≤t+1 by have:=a.full;omega)
  have e₄ : Exec g₂ ρ clear y 23 :=
    .store (a.toConst.literal _ (by decide)) (Ingest.Const.incAt a.toConst _ a.spanReg sz)
      (a.toConst.literal _ (by decide)) zero_read
  have sh : Same g₂ y 6 2 1 :=Same.id.add (i:=0) (by decide) _
  have keep : Same old y 6 0 3 := ((wide s (by decide)).after (wide s₂ (by decide))).after
    (wide sh (by decide))
  have six : Small b 6:=a.space.down (by decide)
  have two : Small b 2:=a.space.down (by decide)
  refine ⟨y,.both e (.both e₁ (.both e₂ e₄)),keep,?_,?_,?_⟩
  · intro i mi
    rw [sh.gr 6 six _ _ small_zero (by decide),s₂.gr 6 six _ _ small_zero (by decide),m i mi]
  · intro i mi
    rw [sh.gr 6 six _ _ (two.down (by decide)) (by decide),m₂ i mi]
  intro l le
  have eq:=totalColumns u even
  have sl : Small b (2*l+1):=sz.down (by omega)
  unfold y
  rw [read_put _ _ _ six sl two _ _ _ fits_zero]
  rcases Nat.lt_or_eq_of_le le with lt|rfl
  · rw [ite_eq_right (by omega),s₂.gr 6 six _ _ two (by decide),s.gr 6 six _ _ two (by decide),f.signed _ lt]
  rw [ite_eq_left (by simp [eq]),amount,ite_eq_right (by omega)]

#print axioms close
end Residual

end Carry.Switch
end Salary
end WordRAM.Native.Low32

