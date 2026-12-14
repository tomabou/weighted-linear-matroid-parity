import PortOwnerFlash
/-! The all-axis survey for a single disclosed unit. Each position uses one pointer step, never a unary offset into another survey. -/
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


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

variable {found : Option (Nat×Nat)}
def walkPaint := block [.inc 36,.inc 37,.inc 37,.inc 38,.inc 39,.inc 40,.inc 41]
def stroke := loop (.le 1 36) (flash ;;ₚ walkPaint)

structure Patched (x y : Ctrl F P) (T U M C W i m d₀ t₀ o j n : Nat)
    (found : Option (Nat×Nat)) : Prop where
  slot : ∀l,l<n→y.index (T+2*l)=
    if hitAt x i m t₀ (j+l) (M+l) (C+l) then o else x.index (T+2*l)
  side : ∀l,l<n→y.index (U+l)=
    if hitAt x i m t₀ (j+l) (M+l) (C+l) then color x (j+l) d₀ m (W+l) found else x.index (U+l)
  keep : ∀p,(p<36 ∨ 46<p)→(∀l,l<n→p≠T+2*l ∧ p≠U+l)→y.index p=x.index p
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem walkPaintRun (sc : Scalars P) (u : Input F P) (c : Cursor x j T U M C W) :
    ∃y,Runs sc u walkPaint x y 7 ∧ Cursor y (j+1) (T+2) (U+1) (M+1) (C+1) (W+1) ∧
    (∀i,i<36 ∨ 41<i→y.index i=x.index i) ∧ y.field=x.field ∧ y.value=x.value ∧ y.result=x.result := by
  let y:=setI (setI (setI (setI (setI (setI (setI x 36 (j+1)) 37 (T+1)) 37 (T+2)) 38 (U+1)) 39 (M+1))
    40 (C+1)) 41 (W+1)
  have t : Runs sc u walkPaint x y 7 :=by
    have e : after sc x [.inc 36,.inc 37,.inc 37,.inc 38,.inc 39,.inc 40,.inc 41]=y:=by
      simp [after,act,setI,put,y,c.pos,c.slot,c.side,c.test,c.tag,c.bit]
    rw [←e];exact straight sc u x _
  refine ⟨y,t,?_,?_,rfl,rfl,rfl⟩
  · constructor <;>rfl
  intro i h
  unfold y;repeat rw [set_ne _ _ (by omega)]

theorem strokeRun (sc : Scalars P) (u : Input F P) (n : Nat)
    (a : Paint x i m d₀ t₀ o found) (c : Cursor x j T U M C W)
    (dim : x.index 1=j+n) (low : 49≤T) (sep : T+2*n≤U)
    (b : U+n≤M) (d : U+n≤C) (f : U+n≤W) :
    ∃y,Runs sc u stroke x y (82*n+1) ∧ Patched x y T U M C W i m d₀ t₀ o j n found := by
  induction n generalizing x j T U M C W with
  | zero =>
    have e : test x (.le 1 36):=by rw [test,dim,c.pos];omega
    exact ⟨x,Runs.stop sc u e _,fun _ h=>by omega,fun _ h=>by omega,fun _ _ _=>rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    have e : ¬test x (.le 1 36):=by rw [test,dim,c.pos];omega
    obtain ⟨y,p,k⟩:=flashRun sc u a c low (by omega) (by omega) (by omega)
    have h (l : Nat) (m : l≤41) : y.index l=x.index l:=k.keep _ (by omega) (by omega) (by omega)
    have c₁ : Cursor y j T U M C W:=⟨(h _ (by decide)).trans c.pos,
        (h _ (by decide)).trans c.slot,(h _ (by decide)).trans c.side,
        (h _ (by decide)).trans c.test,(h _ (by decide)).trans c.tag,(h _ (by decide)).trans c.bit⟩
    obtain ⟨z,q,c₂,z₀,z₁,z₂,z₃⟩:=walkPaintRun sc u c₁
    have keep (l : Nat) (v : l<36 ∨ l=45 ∨ 46<l) (v₁ : l≠T) (v₂ : l≠U) :
        z.index l=x.index l:=(z₀ _ (by omega)).trans (k.keep _ (by omega) v₁ v₂)
    obtain ⟨v,t,hv⟩:=ih (x:=z) (a.move (fun l w=>keep _ (by omega) (by omega) (by omega))) c₂
      (by rw [keep _ (by decide) (by omega) (by omega),dim];omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have high (l : Nat) (hi : U<l) : z.index l=x.index l:=keep _ (by omega) (by omega) (by omega)
    have mem (l : Nat) : hitAt z i m t₀ (j+1+l) (M+1+l) (C+1+l) ↔
        hitAt x i m t₀ (j+(l+1)) (M+(l+1)) (C+(l+1)) := by
      unfold hitAt
      rw [high _ (by omega),high _ (by omega),show j+1+l=j+(l+1) by omega,
        show M+1+l=M+(l+1) by omega,show C+1+l=C+(l+1) by omega]
    refine ⟨v,(Runs.again e (p.seq q) t).mono (by omega),?_,?_,?_,
      hv.field.trans (z₁.trans k.field),hv.val.trans (z₂.trans k.val),hv.res.trans (z₃.trans k.res)⟩
    · intro l ml
      cases l with
      | zero=>
        rw [Nat.mul_zero,Nat.add_zero,hv.keep T (by omega) (fun _ _=>by omega),
          z₀ _ (by omega)]
        exact k.slot
      | succ l=>
        rw [show T+2*(l+1)=T+2+2*l by omega,hv.slot l (by omega),
          keep _ (by omega) (by omega) (by omega)]
        simp only [mem l]
    · intro l ml
      cases l with
      | zero=>
        rw [Nat.add_zero,hv.keep U (by omega) (fun _ _=>by omega),z₀ _ (by omega)]
        exact k.side
      | succ l=>
        rw [show U+(l+1)=U+1+l by omega,hv.side l (by omega),
          high _ (by omega)]
        simp only [mem l]
        unfold color
        rw [high _ (by omega),show W+1+l=W+(l+1) by omega,show j+1+l=j+(l+1) by omega]
    intro l vl no
    rw [hv.keep _ vl (fun j h=>by have := no (j+1) (by omega);omega)]
    have := no 0 (by omega)
    exact keep _ (by omega) (by omega) (by omega)

#print axioms strokeRun

end Arm

end PortOwnerView

