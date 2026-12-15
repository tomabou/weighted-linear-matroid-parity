import WordFieldContactCopyMap
import WordGaugeDeckBits
import PortSeedBare
namespace WordRAM.FieldCPU.ContactSeed.CopyMap
open WordRAM Native
open WordRAM.Native.Low32 (Const)
open WordWide (lit)
open PortChart.Exit (Books)
open WordRAM.FieldCPU.DonorScan.Deck.Bits (Source)
open WordBootGate (save)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false

def cutMask := Expr.load .gram (lit 7) (.reg .ti) (mapVal .inner)

variable {P : Type} {b N g k : Nat} {F : File b} {w : Books P}

theorem cutMaskSource (cfg : Const F.env) (room : Small b N) (key : atReg F.env .ti k)
    (mapEq : ∀i<N,get F.main .gram 31 slot i=(w.copied g i:Int)+1)
    (cap : ∀i<N,w.copied g i<N)
    (cut : ∀j<N,get F.main .gram 7 k (j+1)=FlagBank.bit (w.sets k j)) :
    Source (save F .hit 0) cutMask N 112 (fun j=>(w.zones g k j).toNat) := by
  refine ⟨cfg.neg,?_⟩
  intro i hi
  let ρ:=bind (save F .hit 0).env .inner i
  have c : Const ρ := ⟨cfg.one,cfg.neg,cfg.space⟩
  have pos : atReg ρ .inner i := one_bound (room.down (by omega))
  have tag : atReg ρ .ti k := key
  have v := Eval.load (a:=.gram) (c.literal (h:=F.main) 31 (by decide)) (c.literal 6 (by decide)) (var_read pos)
  change Eval F.main ρ (mapVal .inner) (get F.main .gram 31 slot i) 78 at v
  rw [mapEq _ hi] at v
  have d := Eval.load (a:=.gram) (c.literal (h:=F.main) 7 (by decide)) (var_read tag) v
  rw [cut _ (cap _ hi)] at d
  change Eval F.main ρ cutMask (FlagBank.bit (w.zones g k i)) _ at d
  have small : Small b (w.zones g k i).toNat := c.space.down (by cases w.zones g k i <;> decide)
  have eq : FlagBank.bit (w.zones g k i)=((w.zones g k i).toNat:Int) := by
    cases w.zones g k i <;> rfl
  rw [eq] at d
  exact ⟨_,d,by cases w.zones g k i <;> decide,small⟩

/-- The native tape is independent of which way the row/column card
was turned. This is the exact mask expected by PortTwin.Seed.Bare. -/
theorem insideTurn (p : ParityPeelPass.Gate Nat) (S : Nat→Bool)
    (zone : ∀i,ParityPeelPass.inside p i↔S i=true) :
    (∀i,PortTwin.inside p i=S i) ∧
    (∀i,PortTwin.inside (ParityConnectGate.swapGate p) i=S i) := by
  constructor
  · intro i
    exact Bool.eq_iff_iff.mpr ((PortTwin.inside_eq p i).trans (zone i))
  intro i
  have h := zone i
  unfold ParityPeelPass.inside at h
  cases a:p.tipRow <;> cases c:p.mark i <;> cases d:S i <;>
    simp_all [PortTwin.inside,ParityConnectGate.swapGate,StencilGaugeLane.flags]

#print axioms cutMaskSource
#print axioms insideTurn
end WordRAM.FieldCPU.ContactSeed.CopyMap
