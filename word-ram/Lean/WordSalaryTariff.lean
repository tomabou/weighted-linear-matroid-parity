import WordSalaryInstall
import WordGaugeHistory
import WordGaugeRetain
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

variable {P F : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {X Y : Lex P}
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

open WordOrbit.Raw (changed edges refreshes)
open WordRelative.Source (Phase Journal contactAt)
namespace Tariff
variable {ls : List (Invoice F P)} {c : Cursor sc u}

/-- One origin, one optional donor per changed job, and the two normalizing operations. -/
def one (n t : Nat) := Cash.pay n t+1 + (14+48*n)*(t+1)

def total (c : Cursor sc u) (ls : List (Invoice F P)) :=
  one (grand u) (axes c.x).length +
    ((edges (contactAt c).x ls).map (fun p=>one (grand u) (changed p.1 p.2).length)).sum +
    one (grand u) (axes (contactAt c).x).length +
    Carry.fee u (Source.after c).book.cs.length (axes (Source.after c)).length

def units (c : Cursor sc u) (ls : List (Invoice F P)) :=
  (axes c.x).length + (refreshes (contactAt c).x ls).length + (axes (contactAt c).x).length

def slots (c : Cursor sc u) (ls : List (Invoice F P)) :=
  3*units c ls + (ls.length+2)

theorem aggregate (n : Nat) (last : Sheet F P) (ls : List (Invoice F P)) :
    ((edges last ls).map (fun p=>one n (changed p.1 p.2).length)).sum =
    (27+48*n)*ls.length+(414+28440*(n+1)+48*n)*(refreshes last ls).length := by
  unfold refreshes
  induction ls with
  | nil => simp [edges]
  | cons _ _ ih =>
    rw [edges,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,
      List.length_cons,ih]
    unfold one Cash.pay allowance
    grind

theorem room (q : Cursor sc u) : (axes q.x).length≤6*grand u := by
  obtain ⟨_,_,act⟩:=q.metric
  exact (q.ok.state.bounded act).2

theorem suffix (q : Cursor sc u) :
    Carry.fee u (Source.after q).book.cs.length (axes (Source.after q)).length ≤
      20000*(grand u+1)*(grand u+1) := by
  obtain ⟨ok,_,_,a⟩ :=(Source.cycle q).2.2.2.2
  have t : (axes (Source.after q)).length≤6*grand u := (ok.state.bounded a).2
  have m := RoundState.countAxes ok.state.mounted.st ok.state.even
  change (axes (Source.after q)).length=2*(grand u+(Source.after q).book.cs.length) at m
  have t' := Nat.mul_le_mul t (show (Source.after q).book.cs.length≤3*grand u by omega)
  have s' := Nat.mul_le_mul t (Nat.le_refl (grand u))
  unfold Carry.fee Ingest.charge Ingest.fee Ingest.cost
  rw [←totalColumns _ ok.state.even]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm,
    Nat.mul_left_comm] at *
  omega

theorem phase (h : Phase c ls) :
    slots c ls ≤ 1190*grand u+2 ∧
    total c ls ≤ 12000000*(grand u+1)*(grand u+1) := by
  have x:=room c
  have y:=room (contactAt c)
  have z:=(Raw.phase h).2.1
  have l:=h.bound.1
  constructor
  · unfold slots units;omega
  have q :=suffix c
  have x' :=Nat.mul_le_mul x (Nat.le_refl (grand u))
  have y' :=Nat.mul_le_mul y (Nat.le_refl (grand u))
  have z' :=Nat.mul_le_mul z (Nat.le_refl (grand u))
  have l' :=Nat.mul_le_mul l (Nat.le_refl (grand u))
  unfold total
  rw [aggregate]
  unfold one Cash.pay allowance
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm,
    Nat.mul_left_comm] at *
  omega

variable {tx : List (List (Invoice F P))} {ans : Option (ParityLayout.Pairs Nat)}

inductive Schedule : Cursor sc u → List (List (Invoice F P)) → Nat → Prop where
  | endAt {c : Cursor sc u} {ls : List (Invoice F P)} (p : Phase c ls)
      (done : (Source.after c).debt u=0) : Schedule c [ls] (total c ls)
  | moreAt {c : Cursor sc u} {ls : List (Invoice F P)} {tx : List (List (Invoice F P))}
      {k : Nat} (p : Phase c ls) (busy : 0<(Source.after c).debt u)
      (rest : Schedule (Source.next c busy) tx k) :
      Schedule c (ls::tx) (total c ls + k)

theorem journal (p : Journal c tx ans) :
    ∃ k, Schedule c tx k ∧ k≤tx.length*(12000000*(grand u+1)*(grand u+1)) := by
  induction p with
  | endAt p e => exact ⟨_,.endAt p e,by simpa using (phase p).2⟩
  | moreAt p e _ ih =>
    obtain ⟨k,s,u⟩:=ih
    refine ⟨_,.moreAt p e s,?_⟩
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add u (phase p).2

#print axioms journal
#print axioms phase
end Tariff
end Salary
end WordRAM.Native.Low32

