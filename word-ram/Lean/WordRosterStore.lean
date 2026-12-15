import WordRosterSide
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



def outputAxes : Cmd:=.both (clear 6)
  (.both (endpoints .ti 0 false) (.both (endpoints .tj 1 true) (.both (dummy 0)
    (.both (endpoints .tj 1 false) (.both (endpoints .ti 0 true) (dummy 1))))))

theorem listAt (r : H.Contact sc u) :
    H.board.B.length+H.board.N.length=span u ∧
    (∀i∈H.board.B,i<span u) ∧ (∀i∈H.board.N,i<span u) := by
  have p : (List.range (span u)).Perm (H.board.B++H.board.N):=
    (Compact.Indexed.station r.phase.base r.phase.even).real
  exact ⟨by simpa only [List.length_append,List.length_range] using p.length_eq.symm,
    fun i mi=>List.mem_range.mp (p.mem_iff.mpr (List.mem_append_left _ mi)),
    fun i mi=>List.mem_range.mp (p.mem_iff.mpr (List.mem_append_right _ mi))⟩

theorem writeAxes (a : Registers ρ H u) (src : SourceAt old H u N) (r : H.Contact sc u) :
    ∃g fee,Exec old ρ outputAxes g fee ∧ fee≤55+460*span u+290*H.ledger.cs.length ∧
      Same old g 5 6 1 ∧ Tape g 6 ((axesNext H u).map Ingest.dir) := by
  obtain ⟨len,br,cr⟩:=listAt r
  have b₀:=side a src src.rows (by decide) (by omega) br false
  have b₁:=side a src src.rows (by decide) (by omega) br true
  have n₀:=side a src src.cols (by decide) (by omega) cr false
  have n₁:=side a src src.cols (by decide) (by omega) cr true
  have pre (h : Mem b) : Eval h ρ (.reg .inner) (List.range H.ledger.cs.length).length 1:=by
    rw [List.length_range];exact var_read a.keys
  obtain ⟨g₀,e₀,s₀,t₀⟩:=reset a.toConst (show 6≤9 by decide) old
  obtain ⟨g₁,p₁,e₁,l₁,s₁,t₁⟩:=walk a.toConst (by decide) t₀ (a.room.down
    (by simp;omega)) s₀ b₀ (var_read a.rows)
  have m₁:=List.length_filter_le (fun i=>!Carry.turns H i) H.board.B
  obtain ⟨g₂,p₂,e₂,l₂,s₂,t₂⟩:=walk a.toConst (by decide) t₁ (a.room.down
    (by simp;omega)) s₁ n₁ (var_read a.cols)
  have m₂:=List.length_filter_le (fun i=>Carry.turns H i) H.board.N
  obtain ⟨g₃,p₃,e₃,l₃,s₃,t₃⟩:=walk a.toConst (by decide) t₂ (a.room.down
    (by simp;omega)) s₂ (dummyAt a old 0 (by decide)) (pre _)
  have m₃:=List.length_filter_le (fun _=>true) (List.range H.ledger.cs.length)
  rw [List.length_range] at m₃
  obtain ⟨g₄,p₄,e₄,l₄,s₄,t₄⟩:=walk a.toConst (by decide) t₃ (a.room.down
    (by simp;omega)) s₃ n₀ (var_read a.cols)
  have m₄:=List.length_filter_le (fun i=>!Carry.turns H i) H.board.N
  obtain ⟨g₅,p₅,e₅,l₅,s₅,t₅⟩:=walk a.toConst (by decide) t₄ (a.room.down
    (by simp;omega)) s₄ b₁ (var_read a.rows)
  have m₅:=List.length_filter_le (fun i=>Carry.turns H i) H.board.B
  obtain ⟨g₆,p₆,e₆,l₆,s₆,t₆⟩:=walk a.toConst (by decide) t₅ (a.room.down
    (by simp;omega)) s₅ (dummyAt a old 1 (by decide)) (pre _)
  refine ⟨_,_,.both e₀ (.both e₁ (.both e₂ (.both e₃ (.both e₄ (.both e₅ e₆))))),?_,s₆,?_⟩
  · rw [List.length_range] at l₃ l₆;omega
  have same : (List.range H.ledger.cs.length).filter (fun _=>true)=List.range H.ledger.cs.length:=List.filter_eq_self.mpr (by simp)
  simpa [same,axesNext,moving,inserted,List.append_assoc,Function.comp_def] using t₆

#print axioms writeAxes

end Roster
end Salary
end WordRAM.Native.Low32

