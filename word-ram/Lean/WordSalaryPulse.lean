import WordSalarySwitch
import WordFieldPulseBits
import WordSalaryPin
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


def flipAt (h : Mem b) (x : Sheet F P) (l : Nat) :=
  ∀i<l,get h .gram 11 i 0=bit (turns x.harvest i)

theorem trits (ready : Ready sc u x) (c : Contact x) (lt : j<grand u) :
    turns x.harvest (2*j)=WordRAM.FieldCPU.Pulse.even (WordRAM.FieldCPU.Pulse.delta sc u x j) ∧
    turns x.harvest (2*j+1)=WordRAM.FieldCPU.Pulse.odd (WordRAM.FieldCPU.Pulse.delta sc u x j) := by
  have q:=(WordAudit.renewal ready c).restart.contact
  have p:=(PortEpoch.Physical.Sparse.rearrange q).symm.trans
    (PortEpoch.Physical.Sparse.request q ready.state.prior.main rfl).1
  obtain ⟨e,o⟩:=WordRAM.FieldCPU.Pulse.both ready c lt
  unfold turns
  constructor <;> apply Bool.eq_iff_iff.mpr <;> rw [decide_eq_true_iff,p.mem_iff]
  · exact e
  exact o

def cell : Expr:=.load .gram .zero (.reg .outer) (.reg .dig)
def axis : Expr:=.add (.reg .dig) (.reg .dig)
def pos : Expr:=.add axis (.reg .labels)
def first : Cmd:=.store .gram (lit 11) axis .zero
  (table (fun n=>bit (WordRAM.FieldCPU.Pulse.even n)) cell (-2) 5)
def second : Cmd:=.store .gram (lit 11) pos .zero
  (table (fun n=>bit (WordRAM.FieldCPU.Pulse.odd n)) cell (-2) 5)
def flags : Cmd:=.loop .dig (.reg .ti) (.both first second)

theorem trit (ok : Const ρ) (size : Small b (2*n))
    (start : atReg ρ .outer d) (count : atReg ρ .ti n)
    (infile : ∀j<n,get old .gram 0 d j=α j)
    (bj : -2≤α j ∧ α j≤2) (lt : j<n) (eq : Same old h 11 0 1)
    (decoder : Int→Bool) :
    ∃fee,Eval h (bind ρ .dig j) (table (fun n=>bit (decoder n)) cell (-2) 5)
        (bit (decoder (α j))) fee ∧ fee≤398 := by
  have sj : atReg (bind ρ .dig j) .dig j:=one_bound (count.small.down (by omega))
  have c : Const (bind ρ .dig j):=⟨ok.one,ok.neg,ok.space⟩
  have reg : atReg (bind ρ .dig j) .outer d:=start
  have e : Eval h (bind ρ .dig j) cell (α j) 4:=by
    rw [←infile j lt,←eq.gr 0 small_zero d j (size.down (by omega)) (.inl (by decide))]
    exact .load zero_read (var_read reg) (var_read sj)
  exact c.lookup (n:=5) e _ (by intro z;unfold bit;split <;>decide) (-2) (by omega)

theorem produce (ok : Const ρ) (size : Small b (2*grand u))
    (start : atReg ρ .outer d) (count : atReg ρ .ti (grand u))
    (ready : Ready sc u x) (c : Contact x)
    (infile : ∀j<grand u,get old .gram 0 d j=WordRAM.FieldCPU.Pulse.delta sc u x j)
    (n : Nat) (small : n≤grand u) :
    ∃g fee, Steps old ρ .dig (.both first second) n g fee ∧
      Same old g 11 0 1 ∧ flipAt g x (2*n) ∧ fee≤1+857*n := by
  induction n with
  | zero=>exact ⟨_,_,.start,.id,fun _ l=>by omega,by omega⟩
  | succ j ih=>
    obtain ⟨g,fee,prev,eq,done,le⟩:=ih (by omega)
    have sz:=WordRAM.FieldCPU.Pulse.small (B:=x.line.desk.shelf.B) (xs:=reals sc u x.harvest) j
    have bj : -2≤WordRAM.FieldCPU.Pulse.delta sc u x j ∧ WordRAM.FieldCPU.Pulse.delta sc u x j≤2:=by unfold WordRAM.FieldCPU.Pulse.delta;omega
    let env:=bind ρ .dig j
    have sj : atReg env .dig j:=one_bound (count.small.down (by omega))
    have label : atReg env .labels (1:Nat):=ok.one
    have a : Const env:=⟨ok.one,ok.neg,ok.space⟩
    have hd (y : Mem b) : Eval y env axis (2*j : Nat) 3:=by
      rw [Nat.two_mul,Int.natCast_add]
      exact .add (var_read sj) (var_read sj)
        (by rw [←Int.natCast_add];exact nat_fits (size.down (by omega)))
    have tl (y : Mem b) : Eval y env pos (2*j+1 : Nat) 5:=by
      rw [Int.natCast_add]
      exact .add (hd y) (var_read label)
        (by rw [←Int.natCast_add];exact nat_fits (size.down (by omega)))
    have fit (z : Bool) : Fits b (bit z):=ok.fits (by unfold bit;split <;>decide)
    obtain ⟨e,r⟩:=trits ready c small
    obtain ⟨p,l,hp⟩:=trit ok size start count infile bj small eq WordRAM.FieldCPU.Pulse.even
    rw [←e] at l
    let f:=put g .gram 11 (2*j) 0 (bit (turns x.harvest (2*j)))
    have eq₁ : Same old f 11 0 1:=eq.add (i:=0) (by decide) _
    obtain ⟨q,z,hq⟩:=trit ok size start count infile bj small eq₁ WordRAM.FieldCPU.Pulse.odd
    rw [←r] at z
    refine ⟨_,_,.step prev (count.small.down (by omega))
      (.both (.store (a.literal 11 (by decide)) (hd g) zero_read l)
        (.store (a.literal 11 (by decide)) (tl f) zero_read z)),
      eq₁.add (i:=0) (by decide) _,?_,by omega⟩
    intro i mi
    have si:=size.down (show i≤2*grand u by omega)
    rw [read_put _ _ _ (a.space.down (by decide)) si small_zero _ _ _ (fit _)]
    by_cases cur : i=2*j+1
    · rw [cur,ite_eq_left (by simp)]
    rw [ite_eq_right (by omega)]
    rw [read_put _ _ _ (a.space.down (by decide)) si small_zero _ _ _ (fit _)]
    by_cases cur' : i=2*j
    · rw [cur',ite_eq_left (by simp)]
    rw [ite_eq_right (by omega)]
    exact done _ (by omega)

#print axioms produce

end Carry.Switch
end Salary
end WordRAM.Native.Low32

