import WordGaugeBitmapIntact
import WordGaugeBitmapInit
import WordGiftSizes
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

open WordRAM.FieldCPU.Gift (sizes sizesCode)

structure Saved (ρ ξ:Env b) (c:Cursor sc u):Prop extends Plan ξ c where
  dim:atReg ξ .terms (physical u.n)
  prior:atReg ξ .seen (ρ .old).val
  saved:atReg ξ .outer (ρ .hit).val
  carry:∀r:Reg,r=.blocks∨r=.width∨r=.dig→ξ r=ρ r

variable {ξ θ:Env b}

theorem Saved.keep (a:Saved ρ ξ c)
    (s:∀r:Reg,r≠.blk→ r≠.old→ r≠.hit→ r≠.inner→θ r=ξ r):Saved ρ θ c:=by
  have val {r:Reg} {v:Int} (e:atReg ξ r v) (m:r≠.blk) (n:r≠.old) (p:r≠.hit) (q:r≠.inner):atReg θ r v:=by
    unfold atReg;rw [s _ m n p q];exact e
  refine ⟨⟨⟨val a.one (by decide) (by decide) (by decide) (by decide),
    val a.neg (by decide) (by decide) (by decide) (by decide),
    a.space⟩,
    val a.size (by decide) (by decide) (by decide) (by decide),
    val a.cuts (by decide) (by decide) (by decide) (by decide),
    a.wide⟩,
    val a.dim (by decide) (by decide) (by decide) (by decide),
    val a.prior (by decide) (by decide) (by decide) (by decide),
    val a.saved (by decide) (by decide) (by decide) (by decide),?_⟩
  rintro r (rfl|rfl|rfl) <;> exact (s _ (by decide) (by decide) (by decide) (by decide)).trans
    (a.carry _ (by simp))

def guardCode (T:TensorBlocks.Table):List Code:=sizesCode++
    [.capture .terms (.reg (header T)),.compute false .seen (.reg .old),.compute false .outer (.reg .hit)]

theorem guardPrice (front tail:List Code) (sp:Small b (front.length+6))
    (w:Charged c B B L₀ R₀ w₀ K) (here:labelAt σ (.reg 16)=grand u)
    (phys:labelAt σ (.reg (header T))=physical u.n):
    ∃Y,Run codec I (front++guardCode T++tail) (atPC σ B front.length)
      (.step (atPC σ Y (front.length+6))) 30 ∧
      Saved B.env Y.env c ∧ Y.main=B.main ∧ Y.aux=B.aux:=by
  let segment:List Code:=[.capture .terms (.reg (header T)),.compute false .seen (.reg .old),
    .compute false .outer (.reg .hit)]
  let pr:=front++guardCode T++tail
  have even:=(WordRelative.Source.cycle c).1.restart.present.even
  obtain ⟨G,pre,num,k,fr,main,aux⟩:=sizes (C:=codec) (I:=I) front (segment++tail)
    (sp.down (by omega)) w even here
  rw [←List.append_assoc,List.append_assoc front] at pre
  have first:Run codec I pr (atPC σ B front.length) (.step (atPC σ G (front.length+3))) 21:=pre
  have fetch (i:Nat) (hi:i<6):=WordBootCell.embedded front (guardCode T) tail i hi
  let A:=save G .terms (physical u.n)
  let D:=save A .seen (B.env .old).val
  let Y:=save D .outer (B.env .hit).val
  have start:=captureAt (C:=codec) (I:=I) (σ:=σ) (H:=G) (dst:=.terms) (a:=.reg (header T))
    (sp.down (show front.length+3≤front.length+6 by omega)) (fetch 3 (by decide))
  rw [phys] at start
  have h₁:atReg A.env .old (B.env .old).val:=congrArg Subtype.val (fr .old (by decide) (by decide))
  have h₂:atReg D.env .hit (B.env .hit).val:=congrArg Subtype.val (fr .hit (by decide) (by decide))
  have a:=compute (C:=codec) (I:=I) (σ:=σ) (H:=A) (dst:=.seen)
    (sp.down (show front.length+4≤front.length+6 by omega)) (fetch 4 (by decide)) (var_read h₁) (B.env .old).property
  have z:=compute (C:=codec) (I:=I) (σ:=σ) (H:=D) (dst:=.outer)
    (sp.down (show front.length+5≤front.length+6 by omega)) (fetch 5 (by decide)) (var_read h₂) (B.env .hit).property
  have small:Small b (physical u.n):=by rw [←phys];exact (σ.ix _).isLt
  have env (r:Reg) (i:r ≠ .ti) (j:r ≠ .tj) (l:r ≠ .terms) (k:r ≠ .outer) (m:r ≠ .seen):Y.env r=B.env r:=by
    simp only [Y,D,A,save,WordRAM.bind,ite_eq_right l,ite_eq_right k,ite_eq_right m,fr r i j]
  refine ⟨Y,first.append (.more start (.more a (.one z))),⟨⟨⟨?_,?_,w.reg.fixed.space⟩,num,k,small⟩,
    ownEnv G .terms (nat_fits small),ownEnv A .seen (B.env .old).property,ownEnv D .outer (B.env .hit).property,
    ?_⟩,main,aux⟩
  · unfold atReg;rw [env .labels (by decide) (by decide) (by decide) (by decide) (by decide)];exact w.reg.fixed.one
  · unfold atReg;rw [env .scale (by decide) (by decide) (by decide) (by decide) (by decide)];exact w.reg.fixed.neg
  rintro r (rfl|rfl|rfl) <;>exact env _ (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms guardPrice

end Flag
end Alumni
end Tint
end WordRAM.Native.Low32.Chrono
