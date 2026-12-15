import WordGaugeBitmapPanels
import WordGaugeDeckBits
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
namespace Flag
open PortEpoch.Physical.Sparse (hitCuts expand complete rearrange)
variable {name:Nat→Nat} {col:Bool} {l:Nat}


open WordBootGate (save)

def search (n e:Expr):=Expr.fold .outer .seen n (iteE e (.reg .labels) (.reg .seen))

theorem scan {f:Nat→Bool} (p:Plan ρ c) (pos:atReg ρ .inner l) (m:Small b n)
    (len:Eval h ρ e₁ n t)
    (ok:∀{ξ:Env b}, Plan ξ c→atReg ξ .inner l→∀i<n,atReg ξ .outer i→Reads h ξ e (bit (f i))):
    ∃(v:Bool) (q:Nat),Eval h ρ (search e₁ e) (bit v) q ∧ q≤t+3+(load e+5)*n ∧
      (v=true↔∃i<n,f i=true):=by
  have aux (k:Nat) (le:k≤n):∃(v:Bool) (q:Nat),Iter h ρ .outer .seen
      (iteE e (.reg .labels) (.reg .seen)) k (bit v) q ∧ q≤1+(load e+5)*k ∧
        (v=true↔∃i<k,f i=true):=by
    induction k with
    | zero=>exact ⟨false,_,.start,by omega,by simp⟩
    | succ k ih=>
      obtain ⟨v,q,r,fee,s⟩:=ih (by omega)
      let ξ:=bind2 ρ .outer .seen k (bit v)
      have mk:Small b k:=m.down (by omega)
      have d:Fits b (bit v):=p.fits (by unfold bit;split <;>decide)
      have p':Plan ξ c:=
        ⟨⟨saved p.one (by decide) (by decide),saved p.neg (by decide) (by decide),p.space⟩,
          saved p.size (by decide) (by decide),saved p.cuts (by decide) (by decide),p.wide⟩
      obtain ⟨_,ev,lt⟩:=ok p' (saved pos (by decide) (by decide)) k le (counter mk (by decide))
      by_cases on:f k=true
      · rw [bit,ite_eq_left on] at ev
        exact ⟨true,_,.step r mk d (.no ev (by decide) (var_read p'.one)),by rw [Nat.mul_succ];omega,
          iff_of_true rfl ⟨k,by omega,on⟩⟩
      rw [bit,ite_eq_right on] at ev
      refine ⟨v,_,.step r mk d (.yes ev (var_read (accumulator d))),by rw [Nat.mul_succ];omega,?_⟩
      rw [s];constructor
      · rintro ⟨i,mi,w⟩;exact ⟨i,by omega,w⟩
      rintro ⟨i,mi,w⟩;exact ⟨i,by have :i≠k:=fun z=>on (z ▸ w);omega,w⟩
  obtain ⟨v,q,o,l,s⟩:=aux _ (Nat.le_refl _)
  exact ⟨v,_,.fold len o,by omega,s⟩

def choose (col:Bool):=either (search realE (real col)) (search (.reg .tj) (dummy col))
def bitAt (c:Cursor sc u) (name:Nat→Nat) (col:Bool) (l:Nat):=
  if l∈(axes (src c) col).map name then 1 else 0
def tariff (c:Cursor sc u):=40+2050*totalT c
theorem getChoice (p:Plan ρ c) (s:Panels h c name) (pos:atReg ρ .inner l) (col:Bool):
    ∃k,Eval h ρ (choose col) (bitAt c name col l) k ∧
      k+13*bitAt c name col l≤tariff c ∧ Small b (bitAt c name col l):=by
  have et:span u+2*totalC c=totalT c:=rfl
  have lo:load (real col)+5≤1025:=by cases col <;>decide
  have hi:load (dummy col)+5≤2050:=by cases col <;>decide
  obtain ⟨a,k,act,fl,ar⟩:=scan (f:=left c name col l) p pos
    (p.size.small.down (show span u≤totalT c by omega)) p.real
    (fun a v _ m t=>checkReal a s v col t m)
  obtain ⟨b₀,n,sub,fh,dr⟩:=scan (f:=right c name col l) p pos p.cuts.small (var_read p.cuts)
    (fun a v _ m t=>checkDummy a s v col t m)
  have eq:l∈(axes (src c) col).map name ↔ a=true ∨ b₀=true:=(answer c name col l).trans
    (or_congr ar.symm dr.symm)
  have:=Nat.mul_le_mul_right (span u) lo
  have:=Nat.mul_le_mul_right (totalC c) hi
  unfold tariff bitAt
  by_cases on:a=true
  · rw [ite_eq_left (eq.mpr (.inl on)),Int.natCast_one]
    rw [bit,ite_eq_left on] at act
    exact ⟨_,.no act (by decide) (var_read p.one),by omega,p.space.down (by decide)⟩
  rw [bit,ite_eq_right on] at act
  by_cases d:b₀=true
  · rw [ite_eq_left (eq.mpr (.inr d)),Int.natCast_one]
    rw [bit,ite_eq_left d] at sub
    exact ⟨_,.yes act sub,by omega,p.space.down (by decide)⟩
  rw [ite_eq_right (mt eq.mp (not_or_intro on d)),Int.natCast_zero]
  rw [bit,ite_eq_right d] at sub
  exact ⟨_,.yes act sub,by omega,small_zero⟩

theorem source (p:Plan file.env c) (s:Panels file.main c name) (col:Bool):
    WordRAM.FieldCPU.DonorScan.Deck.Bits.Source (save file .hit 0) (choose col)
      (physical u.n) (tariff c) (bitAt c name col):=by
  refine ⟨p.neg,?_⟩
  intro i mi
  have a:Plan (bind (save file .hit 0).env .inner i) c:=
    ⟨⟨p.one,p.neg,p.space⟩,p.size,p.cuts,p.wide⟩
  exact getChoice a s (one_bound (p.wide.down (by omega))) col
#print axioms source

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
