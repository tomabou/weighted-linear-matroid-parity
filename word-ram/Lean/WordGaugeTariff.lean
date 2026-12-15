import WordGaugeClone
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7600
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

open WordOrbit WordRelative.Source Reopen
open WordOrbit.Address (axes)
open PortBill (physical)
open Ordinary
variable {T : TensorBlocks.Table} {A : Ready sc u x} {bill : Bill} {D E G : PortLedger.Record}
  {gate : Option (Birth F P)} {loss : Option Nat} {bs : List Bill} {r₀ r₁ : Nat}

/-- An exact schedule of all writes, including the empty schedules of
releases that do not immediately latch a fresh gate. -/
inductive Plan (F P : Type) : Sheet F P→List Bill→Sheet F P→Nat→Nat→Prop where
  | nil (x : Sheet F P) : Plan F P x [] x 0 0
  | skip {x y z : Sheet F P} {bill : Bill} {bs : List Bill} {d p : Nat}
      (loss : Option Nat) (patch : Patch x.book y.book loss (none : Option (Birth F P)))
      (tail : Plan F P y bs z d p) : Plan F P x (bill::bs) z d p
  | emit {x y z : Sheet F P} {bill : Bill} {bs : List Bill} {d p : Nat}
      (loss : Option Nat) (g : Birth F P) (patch : Patch x.book y.book loss (some g))
      (tail : Plan F P y bs z d p) :
      Plan F P x (bill::bs) z (d+1) (p+(keys g).length)

theorem plan (path : Path A D y E bs) :
    ∃d p,Plan F P x bs y d p ∧ reward D+2*(d+p)≤reward E := by
  induction path with
  | nil =>exact ⟨_,_,.nil _,by omega⟩
  | cons pay _ ih =>
    obtain ⟨d,p,h,c⟩:=ih
    obtain ⟨lost,e,m,u⟩:=priced pay
    cases e with
    | none =>
      simp only [WordOrbit.Stamp.work] at u
      exact ⟨_,_,.skip lost m h,by omega⟩
    | some g=>
      simp only [WordOrbit.Stamp.work] at u
      exact ⟨_,_,.emit lost g m h,by unfold keys;omega⟩

def total (N d p : Nat) := (109*N+50)*d+51*p
theorem total_emit (N d p : Nat) (g : Birth F P) :
    total N (d+1) (p+(keys g).length) = tariff N (keys g).length+1+total N d p := by
  rw [fee];unfold total;rw [Nat.mul_add,Nat.mul_one];omega

theorem billed (path : Path A D y E bs) (tr : Tracked u x D) (N : Nat) :
    ∃d p,Plan F P x bs y d p ∧ d+p≤6*grand u ∧
      total N d p≤(109*N+51)*(6*grand u) := by
  obtain ⟨d,p,h,c⟩:=plan path
  obtain ⟨_,act⟩:=(path.last tr).2.1
  have bound:=act.rewardBound
  have lim : d+p≤6*grand u:=by omega
  refine ⟨d,p,h,lim,?_⟩
  apply Nat.le_trans _ (Nat.mul_le_mul_left (109*N+51) lim)
  unfold total
  rw [Nat.mul_add,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

theorem cloneBound (a : Ready sc u x) (tr : Tracked u x D) (legal : u.Legal) :
    charge (physical u.n) x.book.cs.length (axes x).length + 1 ≤
      9+(2*grand u)*(14+65*physical u.n) := by
  obtain ⟨_,act⟩:=tr
  have len : (axes x).length≤6*grand u := (a.state.bounded act).2
  have cap :=(WordAudit.sizes legal).2.1
  have e:= (Compact.Indexed.station a.state.mounted.st a.state.even).all.length_eq
  rw [Compact.count,Compact.capacity] at e
  change span u+2*x.book.cs.length=(axes x).length at e
  have base : span u=2*grand u:=by
    have eq:=PortEvent.bounds a.state.even
    unfold span grand;omega
  rw [charge_exact]
  have l:= Nat.mul_le_mul (show x.book.cs.length≤2*grand u by omega)
    (show 14+physical u.n*26+(axes x).length*39≤14+65*physical u.n by omega)
  omega

#print axioms billed
#print axioms cloneBound
end WordRAM.Native.Low32.Chrono
