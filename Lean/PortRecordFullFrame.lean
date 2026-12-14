import PortRecordAll

/-! The stable full-bank theorem exposes both sides of the memory
frame. No word in the chart directory above the arena is altered. -/
namespace PortRecordPlace
open Lean.Grind ParityCode ParityMachine PortChart

theorem commitUpper {F P : Type} [Field F] [IntModule P] [LE P]
    (sc : Scalars P) (x : Ctrl F P) (lo : 104≤x.index 87) (i : Nat)
    (hi : x.index 87≤i) :
    (after sc x sealOps).index i=x.index i := by
  let a := after sc x load
  let b := after sc a (fieldOps 88)
  let c := after sc b (fieldOps 89)
  let d := after sc c (fieldOps 90)
  let z := after sc d (fieldOps 60)
  have pa : a.index 87=x.index 87 := rfl
  have hold : a.index i=x.index i := by
    have n : i≠88 := by omega
    have m : i≠97 := by omega
    simp [a,load,after,act,setI,put,n,m]
  have one : Pushed a b 88 := fieldOp _ (by decide) (by omega)
  have pb := one.next
  have two : Pushed b c 89 := fieldOp _ (by decide) (by omega)
  have pc := two.next
  have three : Pushed c d 90 := fieldOp _ (by decide) (by omega)
  have pd := three.next
  have four : Pushed d z 60 := fieldOp _ (by decide) (by omega)
  change z.index i=x.index i
  rw [four.keep _ (by omega) (by omega),three.keep _ (by omega) (by omega),
      two.keep _ (by omega) (by omega),one.keep _ (by omega) (by omega),hold]

#print axioms commitUpper

end PortRecordPlace

namespace PortRecordBank
open Lean.Grind ParityCode ParityMachine PortChart
open PortRecordScale (Source Assembled ptr)
open PortRecordStable (Ties)
open FiveScanIndex (Tree items)
open PortBill (physical)
open PortScanTariff (packet)
open TensorBlocks (Table)

structure Frame (R S : Nat) (x y : Ctrl F P) : Prop extends Fixed R x y where
  high : ∀ i, S≤i → y.index i=x.index i
  values : ∀ i, S≤i → y.value i=x.value i

structure Stable [LE P] (z : Ctrl F P) (n R p : Nat) (xs : List Nat)
    (f : Nat → Nat) (t : Tree Nat Nat) : Prop extends Image z n R p xs f t where
  ties : Ties z (items t)

variable {F P : Type} {x y z : Ctrl F P} {n l r i R S U p : Nat} {xs ys : List Nat}
  {f : Nat → Nat} {t : Tree Nat Nat}

theorem Frame.join (a : Frame R S x y) (b : Frame S U y z)
    (lo : R≤S) (hi : S≤U) : Frame R U x z :=
  ⟨a.toFixed.join b.toFixed lo,
    fun i m => (b.high i m).trans (a.high i (by omega)),
    fun i m => (b.values i m).trans (a.values i (by omega))⟩

theorem Stable.next [LE P] (h : Stable x n R p xs f t) (v : Fixed S x y)
    (space : top R n≤S) : Stable y n R p xs f t := by
  have lower : R≤top R n := Nat.le_add_right _ _
  have equal (i) (m : i∈items t) :
      PortDeadlineMerge.key y i=PortDeadlineMerge.key x i := by
    obtain ⟨l,u⟩ := h.present m
    unfold PortDeadlineMerge.key;rw [v.vals i (by omega),v.vals _ (by omega)]
  refine ⟨h.toImage.next v space,?_⟩
  exact List.Pairwise.imp_of_mem (by intro a b ma mb e;rw [equal a ma,equal b mb];exact e) h.ties

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P}

theorem published (b : Source x n l r xs) (saved : x.index 58=x.index 97)
    (a : Assembled x y n xs ys f t) (ties : Ties y ys)
    (extra : ∀ i, top (x.index 97) n≤i → y.index i=x.index i) :
    ∃ w, Runs sc u (freeze l r) y w (9*xs.length+9*(64*n)+17) ∧
      Frame (x.index 97) (top (x.index 97) n) x w ∧ w.index 97=top (x.index 97) n ∧
      Stable w n (x.index 97) (x.index 23) xs f t := by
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
  refine ⟨_,h.seq (straight sc u z PortRecordPlace.sealOps),⟨fixed,?_,?_⟩,floor,img,?_⟩
  · intro i high
    exact (PortRecordPlace.commitUpper sc z enough i (by omega)).trans
      ((p.ix i (by omega)).trans (extra i high))
  · intro i high
    exact (congrFun va i).trans (a.vals _ (.inr (by change strip (x.index 97) n≤i;omega)))
  rw [a.nodes]
  simpa only [Ties,PortDeadlineMerge.key,va] using! ties

variable [Std.IsLinearOrder P]

theorem runAll (b : Source x n l r xs) (left : l<58) (right : r<58)
    (blocks : ∀ i∈xs, x.index (ptr x i)=f (ptr x i)+1) :
    ∃ y t, Runs sc u (program l r) x y (cost n xs.length) ∧
      Frame (x.index 97) (top (x.index 97) n) x y ∧ y.index 97=top (x.index 97) n ∧
      Stable y n (x.index 97) (x.index 23) xs f t := by
  let a := after sc x note
  obtain ⟨keep,start,words⟩ := memo b left right blocks
  obtain ⟨z,ys,t,p,h,ties,extra⟩ :=
    PortRecordStable.assemble (sc:=sc) (u:=u) (x:=a) start words
  obtain ⟨y,q,v,floor,img⟩ := published (sc:=sc) (u:=u) start rfl h ties extra
  have low := (bounds b).1
  have max : x.index 97≤top (x.index 97) n := Nat.le_add_right _ _
  refine ⟨y,t,(straight sc u x note).seq (p.seq q),
    ⟨keep.join v.toFixed (Nat.le_refl _),?_,?_⟩,floor,img⟩
  · intro i m
    exact (v.high i m).trans (set_ne _ _ (by omega))
  intro i m
  exact v.values i m

theorem paidAll (T : Table) (b : Source x n l r xs) (left : l<58) (right : r<58)
    (blocks : ∀ i∈xs, x.index (ptr x i)=f (ptr x i)+1) :
    ∃ y t, Runs sc u (program l r) x y (3*physical n*packet T n) ∧
      Frame (x.index 97) (top (x.index 97) n) x y ∧ y.index 97=top (x.index 97) n ∧
      Stable y n (x.index 97) (x.index 23) xs f t := by
  obtain ⟨y,t,p,h⟩ := runAll (sc:=sc) (u:=u) b left right blocks
  exact ⟨y,t,p.mono (pay T b.positive b.lengthOK),h⟩

#print axioms Frame.join
#print axioms Stable.next
#print axioms published
#print axioms runAll
#print axioms paidAll

end PortRecordBank
