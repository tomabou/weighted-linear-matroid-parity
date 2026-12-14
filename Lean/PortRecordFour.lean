import PortRecordAxis

/-!
Consecutive bank writes. The same input role arrays and permanent
endpoint records are reused after every full tournament.
-/
namespace PortRecordBank
open Lean.Grind ParityCode ParityMachine PortChart
open PortRecordScale (Source ptr)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanTariff (packet)
open FiveScanIndex (Tree)

structure Ready (x : Ctrl F P) (n l r : Nat) (xs : List Nat) (f : Nat → Nat) : Prop
    extends Source x n l r xs where
  left' : l<58
  right' : r<58
  blocks : ∀ i∈xs, x.index (ptr x i)=f (ptr x i)+1

variable {F P : Type} {x y z : Ctrl F P} {n l r S : Nat} {xs : List Nat}
  {f : Nat → Nat}

theorem Ready.next (b : Ready x n l r xs f) (v : Fixed (x.index 97) x y)
    (hi : x.index 97≤y.index 97) : Ready y n l r xs f := by
  have left := v.keep l (.inl b.left')
  have right := v.keep r (.inl b.right')
  have base := v.keep 23 (.inl (by decide))
  have dim := v.keep 1 (.inl (by decide))
  have lo := b.low
  have up := b.high
  have min := b.base
  have max := b.arena
  have len := b.length
  refine ⟨⟨b.positive,dim.trans b.dim,by omega,by omega,b.left,b.right,
    by omega,by omega,by omega,?_,b.ordered,b.small⟩,b.left',b.right',?_⟩
  · rw [left]
    exact b.block.copy (fun _ _ _ => v.keep _ (.inr (by omega)))
  intro i m
  have cap := b.small i m
  have eq : ptr y i=ptr x i := by unfold ptr;rw [base]
  rw [eq,v.keep _ (.inr (by unfold ptr;omega))]
  exact b.blocks i m

theorem above (R n : Nat) : R≤top R n := Nat.le_add_right _ _

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P}

theorem Ready.pack (T : Table) (b : Ready x n l r xs f)
    (v : Frame (x.index 97) S x y) (le : x.index 97≤S) (atS : y.index 97=S) :
    ∃ z t, Runs sc u (program l r) y z (3*physical n*packet T n) ∧
      Frame (x.index 97) (top S n) x z ∧ z.index 97=top S n ∧
      Fixed S y z ∧ Stable z n S (x.index 23) xs f t := by
  have b' := b.next v.toFixed (atS ▸ le)
  obtain ⟨z,t,h,e,s,img⟩ := paidAll (sc:=sc) (u:=u) T b'.toSource b'.left' b'.right' b'.blocks
  rw [atS] at e s img
  rw [v.keep 23 (.inl (by decide))] at img
  exact ⟨z,t,h,v.join e le (above _ _),s,e.toFixed,img⟩

def batch := program 27 28 ;;ₚ program 29 30 ;;ₚ program 31 32 ;;ₚ program 33 34

abbrev Lists := Bool → Bool → List Nat
abbrev Trees := Bool → Bool → Tree Nat Nat

def start (R n : Nat) (r s : Bool) :=
  if r then (if s then R else top R n)
  else (if s then top (top R n) n else top (top (top R n) n) n)

theorem batchRun (T : Table) {L : Lists}
    (a : Ready x n 27 28 (L true true) f)
    (b : Ready x n 29 30 (L true false) f)
    (c : Ready x n 31 32 (L false true) f)
    (d : Ready x n 33 34 (L false false) f) :
    ∃ z, ∃ t : Trees, Runs sc u batch x z (12*physical n*packet T n) ∧
      Frame (x.index 97) (x.index 97+24*physical n) x z ∧
      z.index 97=x.index 97+24*physical n ∧
      ∀ r s, Stable z n (start (x.index 97) n r s) (x.index 23) (L r s) f (t r s) := by
  obtain ⟨x₁,t₁,h₁,v₁,s₁,i₁⟩ := paidAll (sc:=sc) (u:=u) T a.toSource a.left' a.right' a.blocks
  have m₁ := above (x.index 97) n
  obtain ⟨x₂,t₂,h₂,v₂,s₂,f₂,i₂⟩ := b.pack (sc:=sc) (u:=u) T v₁ m₁ s₁
  have m₂ := above (top (x.index 97) n) n
  obtain ⟨x₃,t₃,h₃,v₃,s₃,f₃,i₃⟩ := c.pack (sc:=sc) (u:=u) T v₂ (Nat.le_trans m₁ m₂) s₂
  have m₃ := above (top (top (x.index 97) n) n) n
  obtain ⟨x₄,t₄,h₄,v₄,s₄,f₄,i₄⟩ := d.pack (sc:=sc) (u:=u) T v₃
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

#print axioms Ready.next
#print axioms above
#print axioms Ready.pack
#print axioms batchRun

end PortRecordBank
