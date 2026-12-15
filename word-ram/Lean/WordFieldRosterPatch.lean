import WordFieldRosterScan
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

def promote := copy 2 (read0 9) (.load .gram (lit 5) (.add (.reg .outer) (.reg .labels)) (lit 9))
def edit := Cmd.both selectKeys promote

theorem restore (a : Const ρ) (src : Tape h 9 xs) :
    ∃g fee, Exec h ρ promote g fee ∧ fee≤35+74*xs.length ∧ Panel h g 2 ∧ From g 2 xs ∧
      get g .gram 5 0 9=xs.length := by
  have room : Small b xs.length:=by
    have fit : Fits b (get h .gram 5 0 9):=(h .gram (idx b 5) (idx b 0) (idx b 9)).property
    rw [src.count] at fit;exact fit
  obtain ⟨g,x,y,z⟩:=bank a (l:=2) (by decide) room (read a (by decide) src)
      (e₁:=.load .gram (lit 5) (.add (.reg .outer) (.reg .labels)) (lit 9)) (p:=34) (by
    intro j m G keep
    have code:=src.data j m
    have fit : Fits b (get h .gram 5 (j+1) 9):=
      (h .gram (idx b 5) (idx b (j+1)) (idx b 9)).property
    rw [code] at fit
    refine ⟨?_,fit⟩
    have q : Const (bind ρ .outer j):=⟨a.one,a.neg,a.space⟩
    have one : atReg (bind ρ .outer j) .labels (1:Nat):=q.one
    have add : Eval G (bind ρ .outer j) (.add (.reg .outer) (.reg .labels)) (j+1:Nat) 3:=by
      rw [Int.natCast_add]
      exact .add (var_read (one_bound (room.down (Nat.le_of_lt m)))) (var_read one)
        (by rw [←Int.natCast_add];exact nat_fits (room.down m))
    rw [←code,←keep.data _ (a.space.down (by decide)) _ (room.down m) (.inl (by decide)) 9]
    exact .load (q.literal _ (by decide)) add (q.literal _ (by decide)))
  exact ⟨_,_,x,by omega,y,z,(y.data _ (a.space.down (by decide)) _ small_zero
    (.inl (by decide)) _).trans src.count⟩

theorem update (a : Inputs ρ w loss gate) (p : Patch w W loss gate)
    (src : State old B L w.cs) (nd : w.cs.Nodup) :
    ∃g fee,Exec old ρ edit g fee ∧ fee≤279+285*w.cs.length ∧ Shield old g ∧ State g B L W.cs := by
  obtain ⟨g,k,r,le,s,t⟩:=scan a p src.keys nd
  obtain ⟨Y,j,v,cap,u,left,right⟩:=restore a.toConst t
  have len : W.cs.length≤w.cs.length+1:=by
    rw [p.order,Stamp.next]
    have l : (Stamp.rest w.cs loss).length≤w.cs.length:=by
      rw [←filter nd];exact List.length_filter_le _ _
    split
    · rw [List.length_cons];omega
    omega
  have keep {A : List Nat} {d : Nat} (h : From old d A) : From g d A:=by
    intro j m
    have eq:=s.gr 14 (a.space.down (by decide)) d _ (show Small b (idx b j).val from (idx b j).isLt)
      (.inl (by decide))
    have e : idx b (idx b j).val=idx b j:=Fin.ext (idx_eq (idx b j).isLt)
    unfold get at eq;rw [e] at eq
    exact eq.trans (h _ m)
  exact ⟨_,_,.both r v,by omega,(mask s).trans u.hide,
    u.keep a.toConst (by decide) (by decide) (keep src.left),
    u.keep a.toConst (by decide) (by decide) (keep src.right),left,right⟩

#print axioms update
end Roster.Journal
end Salary
end WordRAM.Native.Low32
