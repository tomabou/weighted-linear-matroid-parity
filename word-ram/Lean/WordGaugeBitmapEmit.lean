import WordGaugeBitmapScan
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


def emit (n:Nat):List Code:=loader (choose false) n ++ loader (choose true) (n+14)
def emitFee (c:Cursor sc u):=10+2*((17+tariff c)*physical u.n)
theorem length_emit (n:Nat):(emit n).length=28:=rfl

structure Printed (τ:Ordinary.State b f₀) (c:Cursor sc u) (name:Nat→Nat) (p:Nat):Prop where
  row:∀i<physical u.n,read τ (p+i)=bitAt c name false i
  col:∀i<physical u.n,read τ (p+physical u.n+i)=bitAt c name true i

theorem writeBoth (plan:Plan file.env c) (s:Panels file.main c name)
    (loc:Site prog b n (emit n))
    (base:read σ 27=M) (zero:read σ 29=0) (ptr:read σ 30=p) (count:read σ 36=physical u.n)
    (low:37≤p) (fit:Small b (p+2*physical u.n)):
    ∃τ Y q, Run codec I prog (atPC σ file n) (.step (atPC τ Y (n+28))) q ∧
      Printed τ c name p ∧ Pad σ τ p (2*physical u.n) ∧ Stable file Y ∧ q≤emitFee c:=by
  obtain ⟨g,A,j,one,r,cells,f,u₀,k₀⟩:=transfer (C:=codec) (I:=I) (H:=file) loc.left 
    (source plan s false) base zero ptr count low (fit.down (by omega))
  have next:Plan A.env c:=by
    refine ⟨⟨?_,?_,plan.space⟩,?_,?_,plan.wide⟩
    · unfold atReg;rw [←u₀.2.2 .labels (by decide) (by decide)];exact plan.one
    · unfold atReg;rw [←u₀.2.2 .scale (by decide) (by decide)];exact plan.neg
    · unfold atReg;rw [←u₀.2.2 .ti (by decide) (by decide)];exact plan.size
    · unfold atReg;rw [←u₀.2.2 .tj (by decide) (by decide)];exact plan.cuts
  obtain ⟨τ,Y,q,two,_,more,fr,u₁,k₁⟩:=transfer (C:=codec) (I:=I) (H:=A) loc.right
    (source next (show Panels A.main c name by rw [←u₀.1];exact s) true)
    r.base r.zero r.ptr r.count (by omega) (fit.down (by omega))
  refine ⟨_,_,_,one.append two,⟨?_,?_⟩,⟨?_,fr.data.trans f.data,fr.out.trans f.out⟩,
    ⟨u₀.1.trans u₁.1,u₀.2.1.trans u₁.2.1,fun r a b=>(u₀.2.2 r a b).trans (u₁.2.2 r a b)⟩,
    by unfold emitFee;omega⟩
  · intro i hi
    have z:=cells i hi
    rw [Nat.zero_add] at z
    exact (fr.other _ (fit.down (by omega)) (by omega) (by omega)).trans (z 0 (by simp))
  · intro i hi
    have z:=more i hi
    rw [Nat.zero_add] at z
    exact z 0 (by simp)
  intro i si ok free
  exact (fr.other _ si ok (by omega)).trans (f.other _ si ok (by omega))
#print axioms writeBoth

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
