import WordFieldRosterBank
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


def fetch (base : Expr) := Expr.add (.load .gram (lit 3) (.add base (.reg .outer)) .zero)
  (.reg .scale)

theorem indices (a : Const ρ) (sm : l≤2)
    (src : Flat.Index h w L Ingest.dir r) (sz : Small b r)
    (loc : ∀j<xs.length, L[i+j]?=xs[j]?)
    (bound : Small b (i+xs.length))
    (num : Eval h ρ e₀ xs.length k)
    (base : ∀j<xs.length,∀g, Eval g (bind ρ .outer j) e₁ i p) :
    ∃g,Exec h ρ (copy l e₀ (fetch e₁)) g (k+(1+xs.length*(29+(1+2*l)+1+(7+(p+1+1)+1+1+1+1)+1+3))+2) ∧
      Panel h g l ∧ From g l xs := by
  apply bank a sm (bound.down (by omega)) num
  intro j lt g frame
  have idx : i+j<L.length := by
    obtain ⟨_,mj⟩:=List.getElem?_eq_some_iff.mp
      ((loc j lt).trans (List.getElem?_eq_getElem lt))
    assumption
  have atj : atAxis L (i+j)=atAxis xs j:=by unfold atAxis;rw [loc j lt]
  have real : atAxis L (i+j)∈L:=by
    rw [Cash.axis_eq idx];exact List.getElem_mem idx
  have small : Small b (atAxis xs j):=sz.down (by
    rw [←atj];have:=src.dim _ real;unfold Ingest.dir at this;omega)
  have t:=src.ptr (i+j) idx
  rw [atj] at t
  have u : Const (bind ρ .outer j):=⟨a.one,a.neg,a.space⟩
  have key : Eval g (bind ρ .outer j) (.add e₁ (.reg .outer)) (i+j:Nat) (p+1+1):=by
    rw [Int.natCast_add]
    exact .add (base j lt _) (var_read (one_bound (bound.down (by omega))))
      (by rw [←Int.natCast_add];exact nat_fits (bound.down (by omega)))
  have read : Eval g (bind ρ .outer j) (.load .gram (lit 3) (.add e₁ (.reg .outer)) .zero)
      (Ingest.dir (atAxis xs j)) (7+(p+1+1)+1+1) := by
    rw [←t,←frame.data 3 (a.space.down (by decide)) (i+j) (bound.down (by omega))
      (.inl (by decide)) 0]
    exact .load (u.literal _ (by decide)) key zero_read
  refine ⟨?_,small⟩
  have eq : (Ingest.dir (atAxis xs j):Int)+(-1)=atAxis xs j:=by unfold Ingest.dir;omega
  have ans:=Eval.add read (var_read u.neg) (by rw [eq];exact nat_fits small)
  rw [eq] at ans
  exact ans

def bootKeys := copy 2 (.reg .inner) (.reg .outer)

theorem initial (a : Const ρ) (size : atReg ρ .inner n) (h : Mem b) :
    ∃g,Exec h ρ bootKeys g (1+(1+n*(29+(1+2*2)+1+1+1+3))+2) ∧
      Panel h g 2 ∧ From g 2 (List.range n) := by
  have eq : (List.range n).length=n:=List.length_range
  have v : Eval h ρ (.reg .inner) (List.range n).length 1:=by rw [eq];exact var_read size
  have low : Small b (List.range n).length:=by rw [eq];exact size.small
  have y:=bank a (l:=2) (by decide) low v (e₁:=.reg .outer) (p:=1) (by
    intro j m g _
    have e : atAxis (List.range n) j=j:=by rw [Cash.axis_eq m,List.getElem_range]
    rw [e]
    exact ⟨var_read (one_bound (low.down (by omega))),low.down (by omega)⟩)
  rw [eq] at y
  exact y

#print axioms indices
#print axioms initial
end Roster.Journal
end Salary
end WordRAM.Native.Low32
