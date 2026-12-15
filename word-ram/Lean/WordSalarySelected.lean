import WordSalaryActivate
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
namespace Selected
variable {ls : List (Invoice F P)} {c : Cursor sc u}

open Tariff (slots)
open Carry.Switch (budget)
def single (n v k : Nat) := Select.tariff n v k + (14+48*n)*(k+1)
def more (v : Nat) := 73+1583*v

def total (c : Cursor sc u) (ls : List (Invoice F P)) :=
  single (grand u) (axes c.x).length (axes c.x).length +
    ((edges (contactAt c).x ls).map (fun p=>single (grand u) (axes p.2).length (changed p.1 p.2).length)).sum +
    single (grand u) (axes (contactAt c).x).length (axes (contactAt c).x).length +
    (budget (span u) (Source.after c).book.cs.length + 1 +
      Carry.fee u (Source.after c).book.cs.length (axes (Source.after c)).length)

theorem sum (n : Nat) (last : Sheet F P) (ls : List (Invoice F P)) :
    ((edges last ls).map (fun p=>single n (axes p.2).length (changed p.1 p.2).length)).sum =
    ((edges last ls).map (fun p=>Tariff.one n (changed p.1 p.2).length)).sum +
    ((edges last ls).map (fun p=>more (axes p.2).length)).sum := by
  induction ls with
  | nil => simp [edges]
  | cons _ _ ih =>
    simp only [edges,List.map_cons,List.sum_cons,ih]
    unfold single Select.tariff more Tariff.one
    omega

theorem reads {bs : List Bill} {ts : List (WordAudit.Tick F P)}
    (track : Tracked u x D) (p : Chain a D y E bs ts ls) :
    ((edges y ls).map (fun p=>more (axes p.2).length)).sum ≤ ls.length*more (6*grand u) := by
  induction p with
  | stop => simp [edges]
  | @cons _ _ _ y _ _ _ _ _ _ _ _ _ _ step paid _ _ _ _ rest ih =>
    specialize ih paid.next
    have limit : (axes y).length≤6*grand u := (paid.after.state.bounded
      paid.next.choose_spec).2
    rw [edges,List.map_cons,List.sum_cons,Raw.root rest,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm]
    exact Nat.add_le_add ih (by dsimp only [more];omega)

theorem phase (h : Phase c ls) :
    Tariff.slots c ls ≤ 1190*grand u+2 ∧
    total c ls ≤ 12400000*(grand u+1)*(grand u+1) := by
  obtain ⟨k,cash⟩:=Tariff.phase h
  refine ⟨k,?_⟩
  obtain ⟨D,E,bs,ts,t,p⟩:=h.trace
  have e:=Nat.le_trans (reads t p) (Nat.mul_le_mul_right _ h.bound.1)
  have f:=Tariff.room c
  have g:=Tariff.room (contactAt c)
  obtain ⟨ok,_,_,a⟩ :=(Source.cycle c).2.2.2.2
  have t : (axes (Source.after c)).length≤6*grand u := (ok.state.bounded a).2
  have m := RoundState.countAxes ok.state.mounted.st ok.state.even
  change (axes (Source.after c)).length=2*(grand u+(Source.after c).book.cs.length) at m
  have eq : span u=2*grand u :=(totalColumns _ ok.state.even).symm
  unfold total
  rw [sum]
  have singleEq (n v k : Nat) : single n v k=Tariff.one n k+more v:=by
    unfold single Tariff.one Select.tariff more;omega
  rw [singleEq,singleEq]
  unfold Tariff.total at cash
  simp only [budget,more,eq,Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,
    Nat.one_mul] at cash e ⊢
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
    ∃ k, Schedule c tx k ∧ k≤tx.length*(12400000*(grand u+1)*(grand u+1)) := by
  induction p with
  | endAt p e => exact ⟨_,.endAt p e,by simpa using (phase p).2⟩
  | moreAt p e _ ih =>
    obtain ⟨k,s,u⟩:=ih
    refine ⟨_,.moreAt p e s,?_⟩
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add u (phase p).2

#print axioms journal
#print axioms phase
end Selected
end Salary
end WordRAM.Native.Low32

