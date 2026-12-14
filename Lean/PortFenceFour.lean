import PortFenceFrost
import PortRecordFour

/-! All four consecutive real bank writes preserve noncontiguous provenance. -/
namespace PortFence
open PortIndexFootprint (Safe)
variable {fr : Nat → Prop}
set_option maxHeartbeats 1500000
open Lean.Grind ParityCode ParityMachine PortChart
open PortRecordScale (Source ptr)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanTariff (packet)
open FiveScanIndex (Tree)
open PortRecordBank
variable {F P : Type} {x y z : Ctrl F P} {n l r S : Nat} {xs : List Nat}
  {f : Nat → Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P}

theorem packSafe (T : Table) (b : PortRecordBank.Ready x n l r xs f)
    (upper : ∀ i, x.index 97≤i → fr i) (tags : ∀ i∈xs, fr (ptr x i))
    (v : Frame (x.index 97) S x y) (le : x.index 97≤S) (atS : y.index 97=S) :
    ∃ z t, Runs sc u (program l r) y z (3*physical n*packet T n) ∧
      Frame (x.index 97) (top S n) x z ∧ z.index 97=top S n ∧
      Fixed S y z ∧ Fenced fr z n S (x.index 23) xs f t := by
  have b' := b.next v.toFixed (atS ▸ le)
  obtain ⟨z,t,h,e,s,img⟩ := fencePaid (sc:=sc) (u:=u) T b'.toSource b'.left' b'.right'
    (fun i m => upper i (by omega)) (by intro i hi; unfold ptr; rw [v.keep 23 (.inl (by decide))]; exact tags i hi) b'.blocks
  rw [atS] at e s img
  rw [v.keep 23 (.inl (by decide))] at img
  exact ⟨z,t,h,v.join e le (above _ _),s,e.toFixed,img⟩

theorem batchSafe (T : Table) {L : Lists}
    (upper : ∀ i, x.index 97≤i → fr i) (tags : ∀ r s, ∀ i∈L r s, fr (ptr x i))
    (a : PortRecordBank.Ready x n 27 28 (L true true) f)
    (b : PortRecordBank.Ready x n 29 30 (L true false) f)
    (c : PortRecordBank.Ready x n 31 32 (L false true) f)
    (d : PortRecordBank.Ready x n 33 34 (L false false) f) :
    ∃ z, ∃ t : Trees, Runs sc u batch x z (12*physical n*packet T n) ∧
      Frame (x.index 97) (x.index 97+24*physical n) x z ∧
      z.index 97=x.index 97+24*physical n ∧
      ∀ r s, Fenced fr z n (start (x.index 97) n r s) (x.index 23) (L r s) f (t r s) := by
  obtain ⟨x₁,t₁,h₁,v₁,s₁,i₁⟩ := fencePaid (sc:=sc) (u:=u) T a.toSource a.left' a.right' upper (tags true true) a.blocks
  have m₁ := above (x.index 97) n
  obtain ⟨x₂,t₂,h₂,v₂,s₂,f₂,i₂⟩ := packSafe (sc:=sc) (u:=u) T b upper (tags true false) v₁ m₁ s₁
  have m₂ := above (top (x.index 97) n) n
  obtain ⟨x₃,t₃,h₃,v₃,s₃,f₃,i₃⟩ := packSafe (sc:=sc) (u:=u) T c upper (tags false true) v₂ (Nat.le_trans m₁ m₂) s₂
  have m₃ := above (top (top (x.index 97) n) n) n
  obtain ⟨x₄,t₄,h₄,v₄,s₄,f₄,i₄⟩ := packSafe (sc:=sc) (u:=u) T d upper (tags false false) v₃
    (Nat.le_trans m₁ (Nat.le_trans m₂ m₃)) s₃
  have ends : top (top (top (top (x.index 97) n) n) n) n=x.index 97+24*physical n := by
    unfold top PortBill.physical;omega
  rw [ends] at v₄ s₄
  let t : Trees := fun r s => if r then (if s then t₁ else t₂) else (if s then t₃ else t₄)
  refine ⟨x₄,t,?_,v₄,s₄,?_⟩
  · apply (h₁.seq (h₂.seq (h₃.seq h₄))).mono
    rw [Nat.mul_assoc 3,Nat.mul_assoc 12];omega
  intro r s
  cases r <;> cases s
  · exact i₄
  · exact i₃.next f₄ (Nat.le_refl _)
  · exact (i₂.next f₃ (Nat.le_refl _)).next f₄ m₃
  · exact ((i₁.next f₂ (Nat.le_refl _)).next f₃ m₂).next f₄ (Nat.le_trans m₂ m₃)


#print axioms packSafe
#print axioms batchSafe

end PortFence
