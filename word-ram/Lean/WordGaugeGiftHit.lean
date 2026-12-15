import WordGaugeGiftFeed
namespace WordRAM.Native.Low32.Chrono
open WordWide (lit)
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Stamp
open Ingest (dir bit inc)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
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
open WordRAM.FieldCPU.Gift (Charged Trail)
open Salary.Carry (turns)
namespace Signals

def oldId := addr .outer 5
def sample := Expr.mul (.load .gram (lit 11) (.reg .seen) .zero)
  (.load .gram (lit 7) oldId (inc .seen))
def mark := Expr.test sample (.reg .hit) (.reg .labels)
def active := Expr.fold .seen .hit (.add (.reg .inner) (.reg .inner)) mark

theorem idAt (s:Feed h c) (a:Const ρ) (idx:atReg ρ .outer j) (len:atReg ρ .tj (totalC c))
    (hj:j<totalC c) : Eval h ρ oldId (fromCut c j) 26:=by
  have q:=Ingest.addrAt (h:=h) a _ idx (len.small.down hj) 5 (by decide)
  rw [s.labels _ hj] at q;exact q

theorem obs (s:Feed h c) (a:Const ρ) (idx:atReg ρ .outer j) (len:atReg ρ .tj (totalC c))
    (hj:j<totalC c) (point:atReg ρ .seen i) (mi:i<span u)
    (cap:span u≤physical u.n) (small:Small b (physical u.n)):
    Eval h ρ sample (bit (turns (src c) i && (src c).ledger.sets (fromCut c j) i)) 72:=by
  have mk:fromCut c j∈(src c).ledger.cs:=back (WordRelative.Source.cycle c).1.restart hj
  have l:=Eval.load (a:=.gram) (a.literal (h:=h) (11:Nat) (by decide)) (var_read point) zero_read
  have r:=Eval.load (a:=.gram) (a.literal (h:=h) (7:Nat) (by decide)) (idAt s a idx len hj)
    (Ingest.Const.incAt a _ point (small.down (by omega)))
  rw [s.flip _ mi] at l
  rw [←show dir i=i+1 from rfl,s.bits _ mk i (by omega)] at r
  have eq (x y:Bool):bit (x && y)=bit x*bit y:=by cases x <;> cases y <;>decide
  rw [eq]
  exact .mul l r (a.fits (by rw [←eq];unfold bit;split <;>decide))

theorem obtainHit (s:Feed h c) (a:Const ρ) (idx:atReg ρ .outer j) (len:atReg ρ .tj (totalC c))
    (hj:j<totalC c) (g:atReg ρ .inner (grand u)) (even:u.m%2=0)
    (cap:span u≤physical u.n) (small:Small b (physical u.n)):
    ∃q,Eval h ρ active (bit (hits (src c) (fromCut c j))) q ∧ q≤6+77*span u:=by
  let U:=src c
  let k:=fromCut c j
  have aux (n:Nat) (ln:n≤span u):
      ∃(q:Nat) (v:Bool), Iter h ρ .seen .hit mark n (bit v) q ∧ q≤1+77*n ∧
        (v=true↔∃i<n,turns U i=true ∧ U.ledger.sets k i=true):=by
    induction n with
    | zero=>exact ⟨_,false,.start,by omega,by simp⟩
    | succ n ih=>
      obtain ⟨q,v,p,f,ok⟩:=ih (by omega)
      let e:=bind2 ρ .seen .hit n (bit v)
      have sn:=small.down (show n≤physical u.n by omega)
      have fv:=a.fits (z:=bit v) (by unfold bit;split <;>decide)
      have cn:Const e:=⟨saved a.one (by decide) (by decide),saved a.neg (by decide) (by decide),a.space⟩
      have val:=obs s cn (saved idx (by decide) (by decide)) (saved len (by decide) (by decide))
        hj (counter sn (by decide)) ln cap small
      by_cases on:turns (src c) n=true ∧ (src c).ledger.sets (fromCut c j) n=true
      · rw [show bit (turns (src c) n && (src c).ledger.sets (fromCut c j) n)=1 by rw [on.1,on.2];rfl] at val
        exact ⟨_,true,.step p sn fv (.no val (by decide) (var_read cn.one)),by omega,
          iff_of_true rfl ⟨n,by omega,on⟩⟩
      rw [show bit (turns (src c) n && (src c).ledger.sets (fromCut c j) n)=0 by simp [bit,on]] at val
      refine ⟨_,v,.step p sn fv (.yes val (var_read (accumulator fv))),by omega,?_⟩
      rw [ok]
      constructor
      · rintro ⟨i,mi,o⟩;exact ⟨i,by omega,o⟩
      rintro ⟨i,mi,o⟩
      exact ⟨i,by have :i≠n:=fun e=>on (e ▸ o);omega,o⟩
  obtain ⟨q,v,z,fee,eq⟩:=aux _ (Nat.le_refl _)
  have hr : v=hits U k:=Bool.eq_iff_iff.mpr (eq.trans (hit c k).symm)
  rw [hr] at z
  have sz:Eval h ρ (.add (.reg .inner) (.reg .inner)) (span u) 3:=by
    rw [show span u=grand u+grand u by rw [←PortController.totalColumns u even];omega,Int.natCast_add]
    exact .add (var_read g) (var_read g) (by
      rw [←Int.natCast_add];exact nat_fits (small.down (by rw [←PortController.totalColumns u even] at cap;omega)))
  exact ⟨_,.fold sz z,by omega⟩

#print axioms obtainHit

end Signals
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
