import WordGaugeScalarRun
import WordGaugeClone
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

open Balanced (Extend goal)
open Ingest (inc)
def spawn : Cmd := .store .gram (lit 24) .zero .zero .zero
def read : Expr := .load .digit .zero (.load .gram (lit 13) (inc .outer) .zero) .zero
def copy : Cmd := .store .gram (lit 24) (inc .outer) .zero read
def start : Cmd := .both spawn (.loop .outer (.reg .terms) copy)

structure Source (sc : Scalars P) (x : Sheet F P) (old : Mem b) (B r : Nat) : Prop where
  size : (axes x).length<r
  dense : ∀i,i∈axes x ↔ i<(axes x).length
  sound : ∀i∈axes x, ∃j:Nat,get old .gram 13 (dir i) 0=j ∧
    (mainAxis sc).R (x.book.p i) (get old .digit 0 j 0) ∧ (get old .digit 0 j 0).natAbs≤B

structure Stage (sc : Scalars P) (x : Sheet F P) (old y : Mem b) (B t : Nat) : Prop where
  page : ∀p,Small b p→p≠24→∀i d,get y .gram p i d=get old .gram p i d
  raw : y .digit=old .digit
  zero : Val sc y 0 B 0 0
  base : ∀i<t,Val sc y (dir i) B 1 (x.book.p i)

theorem beginAt (cfg : Const ρ) :
    ∃ y,Exec old ρ spawn y 53 ∧ Stage sc x old y B 0 := by
  let y:=put old .gram 24 0 0 0
  have out : get y .gram 24 0 0=0:=written (cfg.space.down (by decide)) small_zero small_zero fits_zero
  exact ⟨y,.store (cfg.literal 24 (by decide)) zero_read zero_read zero_read,
    (fun p sp np i d=>by simp [y,get,put,idx_eq sp,np]),
    (by funext i j k;simp [y,put]),⟨small_zero,by rw [out];exact (mainAxis sc).zero,by simp [out]⟩,
    fun _ l=>by omega⟩

theorem load (cfg : Const ρ) (src : Source sc x old B r)
    (top : atReg ρ .terms (axes x).length) (fit : Small b B) :
    ∃y,Exec old ρ start y (53+(4+(axes x).length*92)) ∧
      Inputs sc x y B r ∧ (∀p,Small b p→p≠24→∀i d,get y .gram p i d=get old .gram p i d) := by
  obtain ⟨y,run,init⟩:=beginAt (sc:=sc) (x:=x) (old:=old) (B:=B) cfg
  have step (i : Nat) (hi : i<(axes x).length) (h : Mem b) (s : Stage sc x old h B i) :
      ∃ z,Exec h (bind ρ .outer i) copy z 89 ∧ Stage sc x old z B (i+1) := by
    obtain ⟨j,lookup,est,sz⟩:=src.sound i ((src.dense i).mpr hi)
    have sm : Small b (dir i):=top.small.down hi
    let η:=bind ρ .outer i
    have cn : Const η:=⟨one_saved cfg.one (by decide),one_saved cfg.neg (by decide),cfg.space⟩
    have e : atReg η .outer i:=one_bound (top.small.down (by omega))
    have row : Eval h η (inc .outer) (dir i) 3 :=
      Ingest.Const.incAt cn .outer e sm
    have a : Eval h η (.load .gram (lit 13) (inc .outer) .zero) j 32:=by
      rw [←lookup,←s.page 13 (cfg.space.down (by decide)) (by decide)]
      exact .load (cn.literal 13 (by decide)) row zero_read
    let u:=get old .digit 0 j 0
    have ok : Fits b u:=fit.down sz
    have av : Eval h η read u 35:=by
      rw [show u=get h .digit 0 j 0 by unfold u get;rw [s.raw]]
      exact .load zero_read a zero_read
    let z:=put h .gram 24 (dir i) 0 u
    have keep (l : Nat) (sl:Small b l) (ne:l≠dir i) : get z .gram 24 l 0=get h .gram 24 l 0:=by
      rw [read_put _ _ _ (cn.space.down (by decide)) sl small_zero _ _ _ ok,ite_eq_right (by simp [ne])]
    have stored : get z .gram 24 (dir i) 0=u:=written (cn.space.down (by decide)) sm small_zero ok
    have zero:=keep 0 small_zero (by simp [dir])
    refine ⟨z,.store (cn.literal 24 (by decide)) row zero_read av,
      fun p sp np j d=>?_,?_,⟨small_zero,by rw [zero];exact s.zero.value,by rw [zero];exact s.zero.cost⟩,?_⟩
    · simpa [z,get,put,idx_eq sp,np] using s.page p sp np j d
    · rw [←s.raw];funext a b c;simp [z,put]
    intro l ml
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ml) with before|rfl
    · have q:=s.base l before
      have eq:=keep (dir l) q.index (by unfold dir;omega)
      exact ⟨q.index,by rw [eq];exact q.value,by rw [eq];exact q.cost⟩
    exact ⟨sm,by rw [stored];exact est,by rw [stored,Nat.one_mul];exact sz⟩
  obtain ⟨z,run',state⟩:=GaugeClass.loop (i:=.outer) (body:=copy) (c:=89) top
    (fun t h=>Stage sc x old h B t) init step
  exact ⟨z,.both run run',⟨⟨by have:=src.size;omega,state.zero⟩,fun i hi=>
    ⟨Nat.lt_of_le_of_lt ((src.dense i).mp hi) src.size,state.base _ ((src.dense i).mp hi)⟩⟩,state.page⟩

#print axioms load
end WordRAM.Native.Low32.Flat.Main
