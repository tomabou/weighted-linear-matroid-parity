import WordRosterSelect
import WordSalaryRevive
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



def serialize : Cmd:=.both outputAxes (.both reorder orient)

def charge (n m : Nat) := (55+460*n+290*m)+((33+2*((180+265*n)*m))+(33+(177+544*n)*m))

theorem orderedKey (r : H.Restart sc u routes) (mj : j<(reserve H.board).cs.length) :
    atAxis (reserve H.board).cs j=WordOrbit.Packed.old H j := by
  have a:=oldKeys r
  rw [←partition r] at a
  rw [←a,Cash.axis_eq (by rwa [a] : j<((List.range H.ledger.cs.length).map (WordOrbit.Packed.old H)).length),
    List.getElem_map,List.getElem_range]

theorem atMap (m : j<xs.length) : atAxis (xs.map f) j=f (atAxis xs j) := by
  rw [Cash.axis_eq (by simpa using m : j<(xs.map f).length), List.getElem_map,Cash.axis_eq m]

theorem serializeAll (a : Registers ρ H u) (src : SourceAt old H u N) (r : H.Restart sc u routes) :
    ∃g fee,Exec old ρ serialize g fee ∧ fee≤charge (span u) H.ledger.cs.length ∧
      Same old g 5 5 3 ∧ SourceAt g H u N ∧ Incoming g H (axesNext H u) := by
  obtain ⟨g₁,p₁,e₁,l₁,s₁,t₁⟩:=writeAxes a src r.contact
  have h₁:=keepSource src a.space s₁
  obtain ⟨g₂,p₂,e₂,l₂,s₂,t₂⟩:=writeOrder a h₁ r
  have h₂:=keepSource h₁ a.space s₂
  obtain ⟨g₃,p₃,e₃,l₃,s₃,t₃⟩:=writeTurns a h₂ r t₂
  have h₃:=keepSource h₂ a.space s₃
  refine ⟨_,_,.both e₁ (.both e₂ e₃),Nat.add_le_add l₁ (Nat.add_le_add l₂ l₃),⟨?_,?_⟩,h₃,
    h₃.live.incoming h₃.high ?_ ?_ ?_⟩
  · intro x mx i j mj range
    exact (s₃.gr x mx i j mj (by omega)).trans
      ((s₂.gr x mx i j mj (by omega)).trans (s₁.gr x mx i j mj (by omega)))
  · intro x ne;rw [s₃.other x ne,s₂.other x ne,s₁.other x ne]
  · intro j mj
    rw [s₃.gr _ (a.space.down (by decide)) _ _ (a.space.down (by decide)) (by decide),
      t₂.data j mj,orderedKey r mj]
  · intro j mj
    rw [t₃.data j (by simpa using mj),atMap mj,orderedKey r mj]
    rfl
  intro j mj
  rw [s₃.gr _ (a.space.down (by decide)) _ _ (a.space.down (by decide)) (by decide),
    s₂.gr _ (a.space.down (by decide)) _ _ (a.space.down (by decide)) (by decide),
    t₁.data j (by simpa using mj),atMap mj]

theorem cursor (a : Registers ρ (contactAt c).x.harvest u)
    (src : SourceAt old (contactAt c).x.harvest u N) :
    ∃g fee,Exec old ρ serialize g fee ∧ fee≤charge (span u) (contactAt c).x.harvest.ledger.cs.length ∧
      Same old g 5 5 3 ∧ SourceAt g (contactAt c).x.harvest u N ∧
      Incoming g (contactAt c).x.harvest (axes (Source.after c)) := by
  rw [axis c]
  exact serializeAll a src (Source.cycle c).1.restart

variable {dir : Nat→Nat}
theorem stableSalary (a : Const ρ) (s : Same old h 5 5 3)
    (ptr : Cash.Dir old (axes x) dir) (raw : InputAt sc n x old dir r 0) :
    Cash.Dir h (axes x) dir ∧ InputAt sc n x h dir r 0 := by
  have page (p : Nat) (s₀ : Small b p) (ne : p≠5) (i j : Nat) :
      get h .gram p i j=get old .gram p i j:=by
    simpa only [get,show idx b (idx b j).val=idx b j from Fin.ext (idx_eq (idx b j).isLt)]
      using s.gr p s₀ i (idx b j).val (idx b j).isLt (.inl ne)
  have low (i : Nat) (X : Lex P) (u : Has sc old n i X) : Has sc h n i X := by
    obtain ⟨f,z,sh⟩:=u.present
    exact ⟨f,⟨z.addr,fun k mk=>(page 0 small_zero (by decide) i k).trans (z.read _ mk),z.bound⟩,sh⟩
  exact ⟨fun _ mi=>(page 10 (a.space.down (by decide)) (by decide) _ _).trans (ptr _ mi),
    ⟨fun i mi=>⟨(raw.base i mi).1,low _ _ (raw.base i mi).2⟩,raw.zero.1,low _ _ raw.zero.2⟩⟩

#print axioms cursor
#print axioms stableSalary

end Roster
end Salary
end WordRAM.Native.Low32

