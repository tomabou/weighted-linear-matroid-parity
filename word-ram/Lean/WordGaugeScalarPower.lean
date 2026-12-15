import WordGaugeScalarTariff
import WordRenewRoom
namespace WordRAM.Native.Low32.Flat.Main
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open Reopen Reopen.Gauge
open PortController (span grand)
open WordRelative.Source
open Ingest (dir)
open WordWide (lit)
open WordSize (mainAxis)
open Ordinary
set_option linter.unusedSectionVars false
set_option maxRecDepth 6400
set_option maxHeartbeats 2000000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {w : Books P} {r t i j b n m k B K A D : Nat}
  {c : Cursor sc u} {T : TensorBlocks.Table}
  {f : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f} {file : File b} {code : List Code}
  {x : Sheet F P} {old h y z : Mem b} {ρ : Env b} {X Y : ParityPrice.Lex P} {s : Int}

open WordSize (maxPrice)
open WordGlobalWidth (bits reserve)

variable {d W cold : Nat}

def degree (d:Nat) := 32*(d+1)+6
def factor := 2^224
def offset (d n:Nat) := factor*(n+2)^degree d

theorem capFits (cold d n:Nat) : Small (bits cold d n) (2*offset d n) := by
  have top : n+2≤2^logUnit n:=Nat.le_of_lt (Nat.lt_log2_self)
  have bound:=Nat.mul_le_mul_left (2*factor) (Nat.pow_le_pow_left top (degree d))
  rw [Nat.mul_assoc,show factor=(2:Nat)^224 by rfl] at bound
  have exactPower : 2*((2:Nat)^224*(2^logUnit n)^degree d)=2^(225+logUnit n*degree d) := by
    rw [Nat.pow_add, Nat.pow_mul,←Nat.mul_assoc, show 2*((2:Nat)^224)=2^225 by rfl]
  rw [Nat.mul_assoc 2 _ ((2^logUnit n)^degree d),exactPower] at bound
  apply Nat.lt_of_le_of_lt bound
  apply Nat.pow_lt_pow_right (show 1<2 by decide)
  unfold bits WordGlobalWidth.reserve degree logWords
  rw [show (64+1:Nat).log2+1=7 by decide]
  have base : 1≤logUnit n := by unfold logUnit;omega
  rw [Nat.mul_add (logUnit n),Nat.mul_comm (logUnit n) 6,Nat.mul_comm (logUnit n) (32*(d+1)),
    Nat.mul_assoc 32 (d+1),Nat.add_mul (d+1) 1,Nat.one_mul]
  omega

theorem dominates (legal:u.Legal) (weights:W≤(u.n+2)^d) :
    32*maxPrice u W*(u.n+2)^6≤offset d u.n := by
  let n:=u.n+2
  have p : 0<n:=by unfold n;omega
  have h : n≤n^(d+1):=by simpa using Nat.pow_le_pow_right p (show 1≤d+1 by omega)
  have j : W≤n^(d+1):=weights.trans (Nat.pow_le_pow_right p (by omega))
  have b₀ : 2*u.n+W+32≤64*n^(d+1):=by unfold n at *;omega
  have lt : 2^WordSize.bits u W≤128*n^(d+1):=by
    unfold WordSize.bits
    rw [Nat.pow_succ]
    have :=Nat.log2_self_le (show 2*u.n+W+32≠0 by omega);omega
  have main : 32*maxPrice u W≤(128*n^(d+1))^32:=by
    have q := Nat.le_of_lt (WordSize.room u W legal)
    change 32*maxPrice u W≤2^(32*WordSize.bits u W) at q
    rw [Nat.mul_comm 32 (WordSize.bits u W),Nat.pow_mul] at q
    exact q.trans (Nat.pow_le_pow_left lt _)
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm (d+1) 32] at main
  unfold offset degree
  rw [Nat.pow_add,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ main

theorem pricing (re : Reach T sc u x) (legal:u.Legal) (weights:W≤(u.n+2)^d) :
    slots x*WordRenewRoom.cap u W≤offset d u.n := by
  obtain ⟨ok,_,_,_,_,act⟩:=re.authorized
  have small := act.hist.place.bound act.hist.valid.final ok.state.mounted.st.escrow.unique
  have gn : grand u≤2*u.n:=by
    have h:=legal.2.1
    unfold grand ParityPriceDigits.count Input.n at *
    omega
  have q:3≤u.n+2 := by have bound:=legal.2.1;have pos:=legal.1;unfold Input.n at *;omega
  have le : slots x≤(u.n+2)^3 := by
    have t:=Nat.mul_le_mul_right (u.n+2) (Nat.pow_le_pow_left q 2)
    rw [←Nat.pow_succ,show (Nat.succ 2:Nat)=3 by rfl] at t
    unfold slots;omega
  have l : grand u≤(u.n+2)^3 := by
    have t:=Nat.mul_le_mul_right (u.n+2) (Nat.pow_le_pow_left q 2)
    rw [←Nat.pow_succ,show (Nat.succ 2:Nat)=3 by rfl] at t;omega
  have g : slots x*grand u≤(u.n+2)^6:=by
    have := Nat.mul_le_mul le l
    rwa [←Nat.pow_add] at this
  apply Nat.le_trans _ (dominates legal weights)
  rw [WordRenewRoom.cap,show slots x*(32*grand u*maxPrice u W)=
    (32*maxPrice u W)*(slots x*grand u) by ring]
  exact Nat.mul_le_mul_left _ g

#print axioms capFits
#print axioms pricing
end WordRAM.Native.Low32.Flat.Main
