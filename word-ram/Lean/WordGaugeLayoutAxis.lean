import WordGaugeBitmapPocket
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

open WordBootAuxCPU (atPC)
open WordBootGate (save)
open WordRAM.FieldCPU.DonorScan.Deck (read Site Pad)
open WordRAM.FieldCPU.DonorScan.Deck.Bits (loader transfer Stable)
set_option maxHeartbeats 2000000
variable {d₀ M:Nat} {τ:Ordinary.State b f₀}
open WordRAM.FieldCPU.DonorScan.Deck.Issue (cmds len putIx Provides perform frame)
open WordRAM.FieldCPU.DonorScan.Deck (Ink compute)
open WordBootCursor (write write_read write_other)
open WordBootGate (ownEnv captureAt)
open StencilPort (header)
open PortChart (queueBase)
local notation "nodes" => ParityPriceDigits.count
namespace Layout
open WordRAM.FieldCPU.ContactSeed

def slot (r:Bool):=Tint.eq (addr .inner 6) (startE r)
def matchE:=iteE (slot false) (aliasE false)
    (iteE (slot true) (aliasE true) (.reg .dig))
def lookupE:=Expr.fold .outer .dig (.reg .tj) matchE
def entryE:=Expr.add (.test lookupE (addr .inner 6) lookupE) (.reg .scale)

def answer (c:Cursor sc u) (i k:Nat):Nat:=
  if span u≤i ∧ i<span u+2*k then dir (fromAxis c i) else 0

theorem slotAt (p:Plan ρ c) (idx:atReg ρ .outer k) (mk:k<totalC c)
    (d:atReg ρ .inner j) (mj:j<totalT c) (f:Found h c) (r:Bool) :
    Reads h ρ (slot r) (bit (decide (dense c j=side c k r))):=by
  have a:=Ingest.addrAt (h:=h) p.toConst _ d (p.size.small.down mj) 6 (by decide)
  rw [f.roster j (by rw [dimensions];exact mj)] at a
  have x:Reads h ρ (addr .inner 6) (dir (dense c j)):=.raw a (by decide)
  have ms:side c k r<totalT c:=by
    have eq:span u+2*totalC c=totalT c:=rfl
    unfold side;cases r <;>simp <;>omega
  have z:=Reads.equal p.toConst x (p.place idx mk r)
    (p.size.small.down (dense_lt mj)) (p.size.small.down ms)
  simpa [slot,dir] using z

theorem matchAt (p:Plan ρ c) (idx:atReg ρ .outer k) (mk:k<totalC c)
    (d:atReg ρ .inner j) (mj:j<totalT c) (f:Found h c)
    (legal:u.Legal) (re:Reach T sc u (contactAt c).x)
    (a:atReg ρ .dig (answer c (dense c j) k)):
    Reads h ρ matchE (answer c (dense c j) (k+1)):=by
  apply (slotAt p idx mk d mj f false).ite
  · intro e
    have eq:=_root_.of_decide_eq_true e
    rw [eq,answer,ite_eq_left (by simp [side])]
    exact p.link idx mk f legal re false
  intro e
  apply (slotAt p idx mk d mj f true).ite
  · intro u₀
    have eq:=_root_.of_decide_eq_true u₀
    rw [eq,answer,ite_eq_left (by simp [side];omega)]
    exact p.link idx mk f legal re true
  intro v
  have a₀:dense c j≠span u+2*k:=by intro z;simp [z,side] at e
  have a₁:dense c j≠span u+2*k+1:=by intro z;simp [z,side] at v
  rw [show answer c (dense c j) (k+1)=answer c (dense c j) k by unfold answer;split_ifs <;>omega]
  exact .reg a

theorem accumulate (p:Plan ρ c) (d:atReg ρ .inner j) (mj:j<totalT c) (f:Found h c)
    (legal:u.Legal) (re:Reach T sc u (contactAt c).x) (k:Nat) (mk:k≤totalC c):
    ∃t,Iter h ρ .outer .dig matchE k (answer c (dense c j) k) t ∧ t≤1+600*k:=by
  induction k with
  | zero=>
    rw [answer,ite_eq_right (by omega)]
    exact ⟨_,.start,by decide⟩
  | succ k ih=>
    obtain ⟨t,a,cost⟩:=ih (by omega)
    have sp:=p.cuts.small.down (show k≤totalC c by omega)
    have small:Small b (answer c (dense c j) k):=by
      unfold answer;split
      · exact p.wide.down (high legal re (dense_lt mj))
      exact small_zero
    let ρ':=bind2 ρ .outer .dig k (answer c (dense c j) k)
    have p':Plan ρ' c:=⟨⟨saved p.one (by decide) (by decide),saved p.neg (by decide) (by decide),p.space⟩,
      saved p.size (by decide) (by decide),saved p.cuts (by decide) (by decide),p.wide⟩
    obtain ⟨z,v,c₀⟩:=matchAt p' (counter sp (by decide)) mk (saved d (by decide) (by decide))
      mj f legal re (accumulator (nat_fits small))
    have u₀:load matchE≤590:=by decide
    exact ⟨_,.step a sp (nat_fits small) v,by omega⟩
#print axioms accumulate
end Layout

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
