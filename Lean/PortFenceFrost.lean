import PortFencePlanted
import PortRecordFullFrame

/-! The published tree is fenced even when the tournament words are not sealed. -/
namespace PortFence
open PortIndexFootprint (Safe)
variable {fr : Nat → Prop}
set_option maxHeartbeats 1500000
open Lean.Grind ParityCode ParityMachine PortChart
open PortRecordScale (Source Assembled ptr)
open PortRecordStable (Ties)
open FiveScanIndex (Tree items)
open PortBill (physical)
open PortScanTariff (packet)
open TensorBlocks (Table)

open PortRecordBank
structure Fenced (fr : Nat → Prop) [LE P] (z : Ctrl F P) (n R p : Nat) (xs : List Nat)
    (f : Nat → Nat) (t : Tree Nat Nat) : Prop extends Stable z n R p xs f t where
  safe : Safe fr (top R n-4) f z.index t (z.index (top R n-1))

variable {F P : Type} {x y z : Ctrl F P} {n l r i R S U p : Nat} {xs ys : List Nat}
  {f : Nat → Nat} {t : Tree Nat Nat}

theorem Fenced.next [LE P] (h : Fenced fr x n R p xs f t) (v : Fixed S x y)
    (space : top R n≤S) : Fenced fr y n R p xs f t := by
  have lo := h.low
  have b : R≤strip R n := Nat.le_add_right _ _
  obtain ⟨_,e⟩ := h.room
  refine ⟨h.toStable.next v space,?_⟩
  rw [v.keep _ (by omega)]
  exact h.safe.same (fun i _ _ => v.keep _ (by omega))

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P}

theorem publishedSafe (b : Source x n l r xs) (saved : x.index 58=x.index 97)
    (a : Assembled x y n xs ys f t) (ties : Ties y ys)
    (safe : Safe fr (cell (x.index 97) n xs.length) f y.index t (y.index (y.index 60)))
    (extra : ∀ i, top (x.index 97) n≤i → y.index i=x.index i) :
    ∃ w, Runs sc u (freeze l r) y w (9*xs.length+9*(64*n)+17) ∧
      Frame (x.index 97) (top (x.index 97) n) x w ∧ w.index 97=top (x.index 97) n ∧
      Fenced fr w n (x.index 97) (x.index 23) xs f t := by
  have len : y.index l+xs.length=y.index r := by
    rw [a.keep _ (.inl b.left),a.keep _ (.inl b.right),b.length]
  obtain ⟨z,h,p⟩ := PortRecordPlace.hopRun (sc:=sc) (u:=u)
    (Nat.lt_trans b.right (by decide)) len
  have dest := hopAddress b saved a p
  obtain ⟨lo,m,g,v⟩ := bounds b
  have enough : 104≤z.index 87 := by omega
  have e := PortRecordPlace.commit sc z enough
  obtain ⟨fixed,floor,img⟩ := close b saved a p e
  rw [a.keep _ (.inl (by decide)),b.dim] at h
  have va := e.val.trans p.val
  refine ⟨_,h.seq (straight sc u z PortRecordPlace.sealOps),⟨fixed,?_,?_⟩,floor,⟨img,?_⟩,?_⟩
  · intro i high
    exact (PortRecordPlace.commitUpper sc z enough i (by omega)).trans
      ((p.ix i (by omega)).trans (extra i high))
  · intro i high
    exact (congrFun va i).trans (a.vals _ (.inr (by change strip (x.index 97) n≤i;omega)))
  · rw [a.nodes]
    simpa only [Ties,PortDeadlineMerge.key,va] using! ties
  have rwCell : y.index 60=cell (x.index 97) n xs.length := a.cell
  rw [←dest,e.root,p.root,p.ix (y.index 60) (by omega)]
  change Safe fr (z.index 87-4) _ _ _ _
  exact extend (by omega) (safe.same (fun i lo hi => (e.keep _ (by omega)).trans (p.ix _ (by omega))))

variable [Std.IsLinearOrder P]

theorem fenceRun (b : Source x n l r xs) (left : l<58) (right : r<58)
    (upper : ∀ i, x.index 97≤i → fr i) (tags : ∀ i∈xs, fr (ptr x i))
    (blocks : ∀ i∈xs, x.index (ptr x i)=f (ptr x i)+1) :
    ∃ y t, Runs sc u (program l r) x y (cost n xs.length) ∧
      Frame (x.index 97) (top (x.index 97) n) x y ∧ y.index 97=top (x.index 97) n ∧
      Fenced fr y n (x.index 97) (x.index 23) xs f t := by
  let a := after sc x note
  obtain ⟨keep,start,words⟩ := memo b left right blocks
  obtain ⟨z,ys,t,p,h,ties,safe,extra⟩ :=
    PortFence.built (sc:=sc) (u:=u) (x:=a) start upper tags words
  obtain ⟨y,q,v,floor,img⟩  := publishedSafe (sc:=sc) (u:=u) start rfl h ties safe extra
  have low := (bounds b).1
  have max : x.index 97≤top (x.index 97) n := Nat.le_add_right _ _
  refine ⟨y,t,(straight sc u x note).seq (p.seq q),
    ⟨keep.join v.toFixed (Nat.le_refl _),?_,?_⟩,floor,img⟩
  · intro i m
    exact (v.high i m).trans (set_ne _ _ (by omega))
  intro i m
  exact v.values i m

theorem fencePaid (T : Table) (b : Source x n l r xs) (left : l<58) (right : r<58)
    (upper : ∀ i, x.index 97≤i → fr i) (tags : ∀ i∈xs, fr (ptr x i))
    (blocks : ∀ i∈xs, x.index (ptr x i)=f (ptr x i)+1) :
    ∃ y t, Runs sc u (program l r) x y (3*physical n*packet T n) ∧
      Frame (x.index 97) (top (x.index 97) n) x y ∧ y.index 97=top (x.index 97) n ∧
      Fenced fr y n (x.index 97) (x.index 23) xs f t := by
  obtain ⟨y,t,p,h⟩ := fenceRun (sc:=sc) (u:=u) b left right upper tags blocks
  exact ⟨y,t,p.mono (pay T b.positive b.lengthOK),h⟩

#print axioms Fenced.next
#print axioms publishedSafe
#print axioms fenceRun
#print axioms fencePaid

end PortFence
