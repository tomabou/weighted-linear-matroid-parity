import PortOwnerCircuit
/-! Direct leg lookup by the physical stem. A negative result certifies a dormant block. A positive result supplies the exact parent and gate, without ever reading a dormant header. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart.Exit (Ports Plain Station graph Topology)
open PortChart.Exit.Reopen (Shell bud tip headKey block marker cabin cabin_iff Top)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortChart.Exit.Station (forgetKey)
open ParityConnectGate (Below Laminar)
variable {V C p : Nat} {g g₁ : Shelf F} {s : Frontline F P}
variable [Field F] [DecidableEq F]
open BoardCalendar (Log Calibration)
open BoardWalk (Tiles Legs)
open ForestLine.Executable (Roster)
open PortChart.Exit (Turnstile)
open PortChart.Exit.Station (dictionary remarks occupied)
variable [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {δ : Lex P} {z : Log F P} {q : Tiles} {xs : Legs}
  {r b : Nat} {pool : Nat→Roster}


namespace Arm
open BoardCalendar (Driven)
open BoardWalk (keys)
open PortChart.Exit.Station (splitKey splitPool splitPoolAt)
open PortController (grand)
variable {routes : Nat→List Nat} {row : Nat→Nat} {root gate d₀ ℓ : Nat}

def stem (i m : Nat) := if m=0 then 2*(i/2) else m-1

def probe (d₀ r : Nat) : Legs → Option (Nat×Nat)
  | []=>none
  | (a,b)::tail=>if a=d₀ ∨ b=d₀ then some (r,a) else probe d₀ b tail

theorem stemFact (geo : Geometry u g g₁ w k N row) (hi : i∈g₁.axes)
    (on : w.sets k i=true) (key : q.key=splitKey u w k)
    (pack : pool=splitPool u w k routes) :
    (pool (q.key i)).stem=stem i (row i) ∧ q.key (stem i (row i))=q.key i := by
  have y:=geo.head (geo.small _ (geo.subset hi)) on
  rw [pack,key]
  cases e : headKey (forgetKey w k) i with
  | none =>
    rw [e] at y
    change row i=0 at y
    have low:=geo.after.freeBound geo.even hi e
    have eq : splitKey u w k i=i/2:=by rw [splitKey,block,e]
    rw [y,stem,ite_eq_left rfl]
    refine ⟨?_,(geo.after.cell geo.even e low _).mpr (by omega)⟩
    rw [eq,splitPool,ite_eq_left low];rfl
  | some j =>
    rw [e] at y
    change row i=1+bud w j at y
    have z:=(geo.after.headKey_iff.mp e).1
    have b : headKey (forgetKey w k) (bud w j)=some j:=
      geo.after.headKey_iff.mpr ⟨z,cabin_iff.mpr (.inr rfl)⟩
    have eq : splitKey u w k i=grand u + j:=(geo.after.blockAt geo.even hi).mpr e
    rw [show stem i (row i)=bud w j by unfold stem; split <;> omega,eq,splitPoolAt]
    exact ⟨rfl,(geo.after.blockAt geo.even (geo.after.budAxis z.1)).mpr b⟩

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem probeNone (legs : ∀a b,(a,b)∈xs→Driven q pool a b)
    (eq : (pool (q.key i)).stem=d₀) (miss : probe d₀ r xs=none) :
    q.key i∉keys q.key xs := by
  induction xs generalizing r with
  | nil=>simp [keys]
  | cons h xs ih =>
    obtain ⟨a,b⟩:=h
    rw [probe] at miss
    split at miss
    · contradiction
    next ne =>
      intro m
      rcases List.mem_cons.mp m with h|h
      · change q.key i=q.key a at h
        have ok:=legs _ _ List.mem_cons_self
        rw [h] at eq
        rcases ok.2 with u|u
        · exact ne (.inl (u.1.trans eq))
        exact ne (.inr (u.2.trans eq))
      exact ih (fun _ _ e=>legs _ _ (List.mem_cons_of_mem _ e)) miss h

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem probeHit (legs : ∀a b,(a,b)∈xs→Driven q pool a b)
    (paid : z.Packed q pool r ℓ xs) (eq : q.key d₀=q.key i)
    (hit : probe d₀ r xs=some (root,gate)) :
    ∃j n,(gate,j)∈xs ∧ z.Booked q pool root n gate j ∧ q.key gate=q.key i := by
  induction xs generalizing r ℓ with
  | nil=>contradiction
  | cons h xs ih =>
    obtain ⟨a,b⟩:=h
    rw [probe] at hit
    split at hit
    next yes =>
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj hit)
      refine ⟨b,ℓ,List.mem_cons_self,paid.1,?_⟩
      cases yes with
      | inl h=>exact (congrArg q.key h).trans eq
      | inr h=>
        have ok:=legs _ _ List.mem_cons_self
        have bx:=ok.1.1
        grind only
    obtain ⟨j,n,m,book,key⟩:=ih (fun _ _ e=>legs _ _ (List.mem_cons_of_mem _ e)) paid.2 hit
    exact ⟨j,n,List.mem_cons_of_mem _ m,book,key⟩

#print axioms stemFact
#print axioms probeHit
#print axioms probeNone
end Arm

end PortOwnerView

