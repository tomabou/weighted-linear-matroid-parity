import PortIndexPhysical

/-! Exactly the words read by a resident persistent cursor, including
the endpoint's block tag. Broad memory agreement is not needed when a
tournament lives in a hole between old and freshly cloned nodes. -/
namespace PortIndexFootprint
open PortIndexPhysical (Resident)
open FiveScanIndex (Tree)
set_option linter.unusedSectionVars false

inductive Safe (frame : Nat → Prop) (bound : Nat) (f ix : Nat → Nat) :
    Tree Nat Nat → Nat → Prop where
  | nil : Safe frame bound f ix .nil 0
  | node {m : Option Nat} {l r : Tree Nat Nat} {item p lp rp : Nat} :
    100≤p → p+3<bound → 100≤item → item<bound →
    frame item → frame p → frame (p+1) → frame (p+2) → frame (p+3) →
    ix item=f item+1 → ix p=lp → ix (p+1)=item → ix (p+2)=rp →
    ix (p+3)=PortIndexNode.word (.node m l item r) →
    Safe frame bound f ix l lp → Safe frame bound f ix r rp →
    Safe frame bound f ix (.node m l item r) p

theorem Safe.resident {frame : Nat → Prop} {bound : Nat} {f ix : Nat → Nat}
    {t : Tree Nat Nat} {p : Nat} (h : Safe frame bound f ix t p) :
    Resident bound f ix t p := by
  induction h with
  | nil => exact .nil
  | node al ah il ih _ _ _ _ _ e a b c word _ _ il' ir' =>
    exact .node al ah il ih e a b c word il' ir'

theorem Safe.transport {frame frame' : Nat → Prop} {bound bound' : Nat} {f a b : Nat → Nat}
    {t : Tree Nat Nat} {p : Nat} (h : Safe frame bound f a t p) (grow : bound≤bound')
    (same : ∀ i, 100≤i → i<bound → frame i → b i=a i)
    (more : ∀ i, frame i → frame' i) :
    Safe frame' bound' f b t p := by
  induction h with
  | nil => exact .nil
  | @node m l r item p lp rp pl ph il ih fi fp f1 f2 f3 tag al ai ar word _ _ l' r' =>
    refine .node pl (by omega) il (by omega) (more _ fi) (more _ fp) (more _ f1)
      (more _ f2) (more _ f3) ?_ ?_ ?_ ?_ ?_ l' r'
    · rwa [same _ il ih fi]
    · rwa [same _ pl (by omega) fp]
    · rwa [same _ (by omega) (by omega) f1]
    · rwa [same _ (by omega) (by omega) f2]
    · rwa [same _ (by omega) ph f3]

theorem Safe.same {frame : Nat → Prop} {bound : Nat} {f a b : Nat → Nat}
    {t : Tree Nat Nat} {p : Nat} (h : Safe frame bound f a t p)
    (stay : ∀ i, 100≤i → i<bound → b i=a i) :
    Safe frame bound f b t p :=
  h.transport (Nat.le_refl _) (fun i hi out _ => stay i hi out) (fun _ => id)

def Split (lo hi : Nat) (i : Nat) : Prop := i<lo ∨ hi≤i

theorem Safe.outside {lo hi bound bound' : Nat} {f a b : Nat → Nat} {t : Tree Nat Nat} {p : Nat}
    (h : Safe (Split lo hi) bound f a t p) (grow : bound≤bound')
    (same : ∀ i, 100≤i → i<bound → (i<lo ∨ hi≤i) → b i=a i) :
    Safe (Split lo hi) bound' f b t p :=
  h.transport grow same (fun _ => id)

#print axioms Safe.outside
end PortIndexFootprint
