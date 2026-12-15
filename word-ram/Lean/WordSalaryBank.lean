import WordSalaryLimb
import WordSalaryOffset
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

open Cash (Live Shield Held)

def item : Cmd:=.store .gram (lit 10) (.reg .dig) .zero
   (.add (.add (.reg .ti) (.reg .dig)) (.reg .labels))
def book : Cmd:=.loop .dig (.reg .old) item
def setup : Cmd:=.both (draw total) book

theorem scatter (a : Offset ρ n m o) (reg : atReg ρ .old m) (old : Mem b) :
    ∃h,Exec old ρ book h (4+m*32) ∧ Held old h ∧ ∀i<m,get h .gram 10 i 0=(o+i+1 : Nat) := by
  unfold book
  apply GaugeClass.loop reg (fun j g=>Held old g ∧ ∀i<j,get g .gram 10 i 0=(o+i+1 : Nat))
    ⟨.refl,fun _ h=>by omega⟩
  intro j mj g done
  have sc : Const (bind ρ .dig j) := ⟨a.one,a.neg,a.space⟩
  have sj : atReg (bind ρ .dig j) .dig j:=one_bound (reg.small.down (by omega))
  have so : atReg (bind ρ .dig j) .ti o:=a.base
  have fit := a.room.down (show o+j+1≤o+m by omega)
  have sum : Eval g (bind ρ .dig j)
      (.add (.add (.reg .ti) (.reg .dig)) (.reg .labels)) ((o+j+1 : Nat):Int) 5 := by
    rw [Int.natCast_add,Int.natCast_add]
    exact .add (.add (var_read so) (var_read sj) (by unfold Small at fit;unfold Fits;omega))
      (var_read sc.one) (by unfold Small at fit;unfold Fits;omega)
  refine ⟨_,.store (sc.literal _ (by decide)) (var_read sj) zero_read sum,done.1.putAt _ _,?_⟩
  intro i mi
  rw [read_put _ _ _ (a.space.down (by decide)) (reg.small.down (by omega)) small_zero _ _ _ (nat_fits fit)]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ mi) with lt|eq
  · rw [ite_eq_right (by omega)]
    exact done.2 _ lt
  rw [eq,ite_eq_left (by simp)]

def allowance (u : Input F P) := 8+(7+521*(grand u+1))*(span u+1)+(span u)*32
def dirAt (u : Input F P) (i : Nat) :=span u+1+i+1
def free (u : Input F P):=span u+1+span u+1

theorem start (a : Offset ρ (grand u) (span u) (span u+1)) (reg : atReg ρ .old (span u))
    (base : InputAt sc (grand u) x old (fun i=>i+1) (span u+1) 0)
    (data : Retained T sc u x old) :
    ∃h fee,Exec old ρ setup h fee ∧
      Shield old h (grand u) (span u+1) ∧
      InputAt sc (grand u) x h (fun i=>i+1) (span u+1) 0 ∧ Retained T sc u x h ∧
      Live sc h (grand u) (free u) x (dirAt u) ∧ fee≤allowance u := by
  obtain ⟨J,v₀,prog,rfl,rfl,rfl,v,descriptor⟩:=data
  obtain ⟨g,t,w,p,pre,rows,le⟩:=execute a (exact descriptor)
  obtain ⟨h,q,f,keys⟩:=scatter a reg g
  have shield : Shield old h (grand J.u) (span J.u+1) := by
    refine ⟨?_,?_,f.other.trans p.main⟩
    · intro i lt j _
      rw [f.data 0 small_zero (by decide)]
      exact pre _ (a.count.small.down (by omega)) lt j
    intro l sl ge ne i j
    rw [f.data l sl ne,p.plane l sl (by omega)]
  have keep : InputAt J.sc (grand J.u) (initialSheet T J.sc J.u v₀) h (fun i=>i+1) (span J.u+1) 0 :=
    ⟨fun i m=>⟨(base.base i m).1,shield.keep (base.base i m).1 (base.base i m).2⟩,
       base.zero.1,shield.keep base.zero.1 base.zero.2⟩
  have stay : Metadata J h := by
    have t:=shield.grid 5 (a.space.down (by decide)) (by decide) (by decide)
    have l:=shield.grid 6 (a.space.down (by decide)) (by decide) (by decide)
    exact ⟨fun i m=>(t _ _).trans (descriptor.coord i m),fun i m=>(t _ _).trans (descriptor.buddy i m),
      fun i m=>(t _ _).trans (descriptor.direct i m),fun i m=>(t _ _).trans (descriptor.indirect i m),
      fun i m=>(t _ _).trans (descriptor.swing i m),(l _ _).trans descriptor.line,
      (l _ _).trans descriptor.top,(l _ _).trans descriptor.mate⟩
  refine ⟨_,_,.both w q,shield,keep,⟨J,v₀,prog,rfl,rfl,rfl,v,stay⟩,
    ⟨⟨?_,by unfold free;omega,keep.zero.2⟩,?_⟩,?_⟩
  · intro i mi
    have lt:=List.mem_range.mp ((PortLaunch.launchedAxes v).2.mem_iff.mpr mi)
    refine ⟨by unfold free dirAt;omega,f.keep ?_⟩
    exact ⟨_,rows (i+1) lt,shadow v lt⟩
  · intro i mi
    exact keys _ (List.mem_range.mp ((PortLaunch.launchedAxes v).2.mem_iff.mpr mi))
  unfold allowance;rw [show 512+9=521 from rfl] at le;omega

#print axioms start

end Opening
end Salary
end WordRAM.Native.Low32

