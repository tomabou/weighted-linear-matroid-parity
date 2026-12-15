import WordFieldRestartSigned
import WordHighRooted
import WordFieldContactCopyHistory

namespace WordRAM.FieldCPU.Restart
open Lean.Grind WordRAM Ordinary Native ParityCode PortChart.Exit ForestLine.Executable
open PortBill (physical)
open Low32.Chrono
open WordRAM.Native.Bias.Pay.Cycle (ArchiveFrame)
open WordRAM.FieldCPU.ContactSeed.CopyMap (History)
set_option maxHeartbeats 650000

variable {b : Nat} {h z : Mem b}

theorem SignedFrame.plane (fr : SignedFrame h z) (cap : Small b i)
    (p : i≠8) (q : (idx b i).val≠13) : ∀j k,get z .gram i j k=get h .gram i j k := by
  intro j k
  have v:=fr.gram i (idx b j).val k cap (idx b j).isLt (.inl p) (.inl p) (.inl q)
  have e : idx b (idx b j).val=idx b j:=Fin.ext (idx_eq (idx b j).isLt)
  simpa only [get,e] using v

theorem SignedFrame.archive {H G:File b} (fr:SignedFrame H.main G.main) (cap:Small b 66) :
    ArchiveFrame H G := by
  intro k hk i
  have t:(idx b k).val=k:=idx_eq (cap.down (by omega))
  have v:=fr.gram 13 (idx b i).val k (cap.down (by decide)) (idx b i).isLt
    (.inl (by decide)) (.inl (by decide)) (.inr (.inr (.inl (by rw [t];omega))))
  have e : idx b (idx b i).val=idx b i:=Fin.ext (idx_eq (idx b i).isLt)
  simpa only [get,e] using v

theorem SignedFrame.history {P : Type} {w : Books P} {N : Nat}
    (fr:SignedFrame h z) (cap:Small b 66) (a:History h w N) : History z w N := by
  have p:=fr.plane (i:=2) (cap.down (by decide)) (by decide) (by rw [idx_eq (cap.down (by decide))];decide)
  exact ⟨fun i hi=>(p _ _).trans (a.left i hi),fun i hi=>(p _ _).trans (a.right i hi),a.bound⟩

theorem SignedFrame.track (fr:SignedFrame h z) (cap:Small b 66)
    (r:tracks h 0 N name) : tracks z 0 N name :=
  fun i hi=>(fr.gram 8 0 i (cap.down (by decide)) small_zero (.inr (by decide))
    (.inr (by decide)) (.inl (by rw [idx_eq (cap.down (by decide))];decide))).trans (r _ hi)

#print axioms SignedFrame.archive
#print axioms SignedFrame.history
#print axioms SignedFrame.track
end WordRAM.FieldCPU.Restart
