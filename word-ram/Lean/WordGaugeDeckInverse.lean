import WordGaugeProjectDeck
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
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {b m n d p t q i k r j N : Nat} {ρ : Env b} {h old out : Mem b} {w W : Books P}
  {R : Reg} {a f : Nat→Nat} {g : Birth F P}

namespace Tint
open Ordinary WordRelative.Source WordOrbit.Stamp.Color
variable {f₀ : Nat} {codec : Codec F f₀} {I : InputROM b f₀} {σ : State b f₀}
    {file : File b} {prog : List Code} {T : TensorBlocks.Table}
    {G : Book P} {s : Frontline F P}
    {e e₁ e₂ : Expr} {x₁ x₂ z₁ z₂ : Int}


namespace Alumni
open Salary.Roster
open WordOrbit.Packed (previous back)
open PortBill (physical)
open Flat (atAxis baseBook fromAxis fromCut)
open Ingest (Same)
variable {c:Cursor sc u} {U:Harvest F P} {B H:File b} {L₀:Nat→Nat→Int} {K R₀ w₀:Nat}
variable {xs:List Nat}

open WordRAM.Native.Low32.Chrono.Tint.Archive (count size)
local notation "totalC" => WordRAM.Native.Low32.Chrono.Tint.Archive.count
local notation "totalT" => WordRAM.Native.Low32.Chrono.Tint.Archive.size
open Ingest (addr sw)

def decodeOld (c:Cursor sc u) := (Compact.axis (span u) (baseBook c)).put
def inverse (h:Mem b) (c:Cursor sc u) (t n:Nat):=
  ∀i<n,get h .gram 8 28 (dir i)=if decodeOld c i<t then (dir (decodeOld c i):Int) else 0
def erasedE := Cmd.store .gram (lit 8) (lit 28) (inc .inner) .zero
def scatterE := Cmd.store .gram (lit 8) (lit 28)
  (.load .gram (lit 8) (lit 27) (inc .inner)) (inc .inner)
def sendCmd:=Cmd.both (.loop .inner (.reg .terms) erasedE) (.loop .inner (.reg .ti) scatterE)

theorem erased (cn:Const ρ) (len:atReg ρ .terms N) (h:Mem b) (c:Cursor sc u):
    ∃y,Exec h ρ (.loop .inner (.reg .terms) erasedE) y (4+N*82) ∧
      Frame h y 8 28 ∧ inverse y c 0 N:=by
  apply GaugeClass.loop len (fun j y=>Frame h y 8 28 ∧ inverse y c 0 j)
    ⟨.id,fun _ m=>by omega⟩
  rintro i mi y ⟨fr,o⟩
  have a:Const (bind ρ .inner i):=⟨cn.one,cn.neg,cn.space⟩
  have si:Small b (dir i):=len.small.down mi
  have k:=Ingest.Const.incAt (h:=y) a .inner (one_bound (len.small.down (Nat.le_of_lt mi))) si
  refine ⟨_,.store (a.literal _ (by decide)) (a.literal _ (by decide)) k zero_read,fr.put _ _,?_⟩
  intro j mj
  rw [read_put _ _ _ (cn.space.down (by decide)) (cn.space.down (by decide)) (show Small b (dir j) from si.down mj)
    _ _ _ (nat_fits small_zero),ite_eq_right (Nat.not_lt_zero _)]
  split
  · rfl
  next ne=>
    have :j≠i:=by rintro rfl;exact ne ⟨rfl,rfl,rfl,rfl⟩
    simpa only [ite_eq_right (Nat.not_lt_zero _)] using o j (by omega)

theorem mapped.keep (m:mapped h c t) (fr:Frame h out 8 28) (s:Small b 66):mapped out c t:=
  fun _ mi=>(fr.gr _ (s.down (by decide)) _ (s.down (by decide)) (.inr (by decide)) _).trans (m _ mi)

theorem invProgram (p:Plan file.env c) (m:mapped file.main c (totalT c))
    (len:atReg file.env .terms (physical u.n)) (code:Native.fetch prog σ=.execute false sendCmd):
    ∃y,Run codec I prog ⟨σ,file⟩ (.step ⟨Ordinary.next σ,{file with main:=y}⟩)
        ((4+physical u.n*82)+(4+totalT c*157)+1) ∧
      Frame file.main y 8 28 ∧ mapped y c (totalT c) ∧ inverse y c (totalT c) (physical u.n):=by
  obtain ⟨h,ev,fr,zero⟩:=erased p.toConst len file.main c
  have run:∃y,Exec h file.env (.loop .inner (.reg .ti) scatterE) y (4+totalT c*157) ∧
      Frame file.main y 8 28 ∧ inverse y c (totalT c) (physical u.n):=by
    apply GaugeClass.loop p.size (fun j y=>Frame file.main y 8 28 ∧ inverse y c j (physical u.n)) ⟨fr,zero⟩
    rintro j mj y ⟨s,o⟩
    have a:Const (bind file.env .inner j):=⟨p.one,p.neg,p.space⟩
    have sj:Small b (dir j):=p.size.small.down mj
    have k:=Ingest.Const.incAt (h:=y) a .inner (one_bound (p.size.small.down (Nat.le_of_lt mj))) sj
    have v:=Eval.load (a:=.gram) (a.literal 8 (by decide)) (a.literal 27 (by decide)) k
    change Eval _ _ _ (get _ .gram 8 27 (dir j)) _ at v
    rw [m.keep s p.space _ mj] at v
    refine ⟨_,.store (a.literal _ (by decide)) (a.literal _ (by decide)) v k,s.put _ _,?_⟩
    intro i mi
    rw [read_put _ _ _ (p.space.down (by decide)) (p.space.down (by decide))
      (show Small b (dir i) from len.small.down mi) _ _ _ (nat_fits (show Small b (j+1) from sj))]
    have eq:dir i=dir (fromAxis c j) ↔ decodeOld c i=j:=by
      constructor
      · intro u
        have e:i=fromAxis c j:=Nat.add_right_cancel u
        rw [e];exact Compact.Alias.encode _ _
      intro e;rw [←e];exact congrArg dir (Compact.Alias.decode _ _).symm
    simp only [eq,o i mi]
    by_cases h:decodeOld c i=j
    · simp [h,dir]
    rw [ite_eq_right (by simp [h])]
    by_cases d:decodeOld c i<j
    · rw [ite_eq_left d,ite_eq_left (by omega)]
    rw [ite_eq_right d,ite_eq_right (by omega)]
  obtain ⟨y,t,s,o⟩:=run
  refine ⟨y,.one ?_,s,m.keep s p.space,o⟩
  unfold Tick;rw [code];exact .execute (.both ev t)

#print axioms invProgram
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
