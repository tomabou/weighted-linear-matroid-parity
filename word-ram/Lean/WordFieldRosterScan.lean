import WordFieldRosterStart
import WordGaugeFlow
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


def except : Option Nat→Int
  | none=>-1
  | some i=>i

def retain (loss : Option Nat) (i : Nat) : Bool := decide ((i:Int)≠except loss)

theorem filter (nd : xs.Nodup) : xs.filter (retain loss)=rest xs loss := by
  cases loss with
  | none =>
    rw [List.filter_eq_self.mpr (by intro a _;simp only [retain,except];exact _root_.decide_eq_true (by omega))]
    rfl
  | some i=>
    rw [Stamp.rest,nd.erase_eq_filter]
    apply List.filter_congr
    intro j _
    by_cases e : j=i
    · simp [retain,except,e]
    have h : (j:Int)≠i:=by omega
    exact (_root_.decide_eq_true h).trans (bne_iff_ne.mpr e).symm

def skip := Expr.test (.add (label 2 .outer) (.mul (.reg .scale) (.reg .old)))
  .zero (.reg .labels)

theorem survey (a : Const ρ) (cuts : atReg ρ .inner xs.length) (del : atReg ρ .old (except loss))
    (src : From old 2 xs) (space : ∀i∈xs,Small b (i+1)) :
    Segment old ρ 9 xs id (retain loss) (label 2 .outer) skip 36 42 := by
  intro j m g fr
  have ok : Const (bind ρ .outer j):=⟨a.one,a.neg,a.space⟩
  have small:=space _ (Flat.axis_mem m)
  have idx : atReg (bind ρ .outer j) .outer j:=one_bound (cuts.small.down (Nat.le_of_lt m))
  have read:=lookup ok idx src (by decide) m fr
  refine ⟨⟨_,read,by decide⟩,small.down (by simp),?_⟩
  have oldreg : atReg (bind ρ .outer j) .old (except loss):=del
  have qfit:=del.fit
  have minus:=Eval.mul (h:=g) (var_read ok.neg) (var_read oldreg) (by
    unfold Fits at *;simp only [Int.neg_mul,Int.one_mul,Int.natAbs_neg];exact qfit)
  have delta:=Eval.add read minus (by
    simp only [Int.neg_mul,Int.one_mul]
    unfold Fits at *;unfold Small at small
    cases loss <;>simp only [except] at * <;>omega)
  simp only [Int.neg_mul,Int.one_mul] at delta
  by_cases eq : (atAxis xs j:Int)=except loss
  · have e : (atAxis xs j:Int) + -except loss=0:=by omega
    rw [e] at delta
    simp only [retain,eq,ne_eq,not_true_eq_false,decide_false,Bool.toNat_false]
    exact ⟨_,.yes delta zero_read,by decide⟩
  have e : (atAxis xs j:Int) + -except loss≠0:=by omega
  rw [show retain loss (atAxis xs j)=true from decide_eq_true eq]
  exact ⟨_,.no delta e (var_read ok.one),by decide⟩

def selectKeys := Cmd.both (clear 9) (.both (emit 9 (.reg .ti) (.reg .blk))
  (.loop .outer (.reg .inner) (emit 9 (label 2 .outer) skip)))

structure Inputs (ρ : Env b) (w : Books P) (loss : Option Nat) (gate : Option (Birth F P)) : Prop
    extends Const ρ where
  cuts : atReg ρ .inner w.cs.length
  lossAt : atReg ρ .old (except loss)
  flag : atReg ρ .blk (charge gate)
  head : atReg ρ .ti (if gate.isSome then Chrono.slot w loss else 0 : Nat)
  spaceCut : Small b (w.cs.length+1)
  values : ∀i∈w.cs,Small b (i+1)

theorem scan (a : Inputs ρ w loss gate) (p : Patch w W loss gate)
    (src : From old 2 w.cs) (nd : w.cs.Nodup) :
    ∃g fee,Exec old ρ selectKeys g fee ∧ fee≤170+211*w.cs.length ∧ Same old g 5 9 1 ∧ Tape g 9 W.cs := by
  obtain ⟨g,e,f,t⟩:=reset a.toConst (d:=9) (by decide) old
  obtain ⟨i,v⟩:∃i:Nat,atReg ρ .ti i ∧ (gate.isSome=true→i=Chrono.slot w loss):=by
    exact ⟨if gate.isSome then Chrono.slot w loss else 0,a.head,fun h=>ite_eq_left h⟩
  obtain ⟨y,k,r,le,s,u⟩:=step (flag:=gate.isSome) a.toConst (by decide) t
    (a.space.down (by decide)) (a₀:=.reg .ti) (l:=1) ⟨_,var_read v.1,by decide⟩ v.1.small
    (a₁:=.reg .blk) (k:=1) (fun _ _=>⟨_,var_read a.flag,by decide⟩)
  have cap : Small b (([]++if gate.isSome then [i] else []).length+w.cs.length):=by
    apply a.spaceCut.down
    cases gate.isSome <;>simp <;>omega
  obtain ⟨out,k',run,bill,z,q⟩:=walk a.toConst (by decide) u cap (f.after s)
    (survey a.toConst a.cuts a.lossAt src a.values) (var_read a.cuts)
  refine ⟨_,_,.both e (.both r run),by omega,z,?_⟩
  rw [p.order,Stamp.next]
  rw [filter nd,List.map_id] at q
  split
  · rename_i on;rw [v.2 on] at q;simp only [on,ite_true,List.nil_append,List.cons_append] at q
    exact q
  rename_i off
  simp only [off,List.nil_append] at q
  exact q

#print axioms scan
end Roster.Journal
end Salary
end WordRAM.Native.Low32
