import PortStoreABI

/-!
The same fixed command executes each operation, selected by register
17. No extra instruction, dynamic jump or uncharged interpreter is
introduced. Each primitive returns the same reusable buffer invariant.
-/
namespace PortDispatch
open Lean.Grind PortBill PortStoreABI StencilCode StencilRelink
open RollCode (Tape)
open RollKernel (Recipe)
open FiveStore (Store Op Vec)
open FiveStoreBudget (tick)
open FiveBound (width)
open StencilSwitch (Same)
open StencilEdit (Kind)

variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F}
  {s z : Store F} {o : Op F} {kind : Kind} {u v : Vec F}
  {D W tag k d r : Nat} {H : List Nat} {col : Bool}
  (a : Recipe .rect (2*k) (4*k+1)) (n : Nat)

def cmd := StencilSwitch.select (branch a) 7

theorem capacity (n : Nat) : physical n≤64*width n*width n := by
  rw [Nat.mul_assoc,←Nat.pow_two]
  exact Nat.mul_le_mul_left _ (FiveBound.width_cover n)

theorem padded (n : Nat) : width n ≤ TensorAVZ.middle .rect (physical n) :=
  FiveBound.width_iff.mpr (Nat.le_trans (by omega) (FiveBound.width_cover (64*n)))

theorem route (b : Buffer a.tab s (physical n) (width n) D x) (valid : tag<7)
    (eq : x.ix 17=tag) (post : Tape F → Prop)
    (serve : ∀ y, Same x y → Buffer a.tab s (physical n) (width n) D y →
      ∃ u, Runs (branch a tag) y u W ∧ Buffer a.tab z (physical n) (width n) D u ∧
        Frame a.tab (physical n) D y u ∧ post u)
    (keep : ∀ y u, Same y u → post y → post u) :
    ∃ y, Runs (cmd a) x y (W+18) ∧ Buffer a.tab z (physical n) (width n) D y ∧
      Frame a.tab (physical n) D x y ∧ post y := by
  let result := fun y => Buffer a.tab z (physical n) (width n) D y ∧
      Frame a.tab (physical n) D x y ∧ post y
  have serve' : ∀ y, Same x y → ∃ u, Runs (branch a tag) y u W ∧ result u := by
    intro y f
    obtain ⟨p,r⟩ := transfer b f
    obtain ⟨u,g,l,h,q⟩ := serve y f p
    exact ⟨u,g,l,r.trans h,q⟩
  have keep' : ∀ y u, Same y u → result y → result u := by
    intro y u f h
    obtain ⟨p,r⟩ := transfer h.1 f
    exact ⟨p,h.2.1.trans r,keep y u f h.2.2⟩
  obtain ⟨y,g,h,_⟩ := StencilSwitch.run (branch a) (by decide : 7≤7) valid eq serve' keep'
  exact ⟨y,g.mono (by omega),h⟩

theorem read (b : Buffer a.tab s (physical n) (width n) D x) (tag : x.ix 17=0)
    (hi : x.ix 20<physical n) (hj : x.ix 21<physical n) :
    ∃ y, Runs (cmd a) x y (StencilRawRead.cost a.tab (width n)+18) ∧
      Buffer a.tab s (physical n) (width n) D y ∧ Frame a.tab (physical n) D x y ∧
      y.mem 1=FiveStore.eval s (x.ix 20) (x.ix 21) := by
  apply route a n b (by decide : 0<7) tag
    (fun y => y.mem 1=FiveStore.eval s (x.ix 20) (x.ix 21))
  · intro y f p
    have i := f.fixed 20 (by decide) (by decide)
    have j := f.fixed 21 (by decide) (by decide)
    obtain ⟨u,e,val,l,r⟩ := StencilBufferIO.run p (capacity n) (by omega) (by omega)
    exact ⟨u,e,l,r,by rw [val,i,j]⟩
  intro y u f h
  rw [f.mem];exact h

theorem editBranch (kind : Kind) : branch a (editTag kind)=StencilEdit.cmd a kind := by
  cases kind with
  | rank => rfl
  | retire col => cases col <;> rfl

theorem edit (b : Buffer a.tab s (physical n) (width n) D x)
    (h : StencilEdit.Input x (physical n) (width n) kind o) (tag : x.ix 17=editTag kind) :
    ∃ y z j, tick (width n) s o=some (z,j) ∧
      Runs (cmd a) x y (StencilEdit.fee a (physical n) (width n) j+18) ∧
      Buffer a.tab z (physical n) (width n) D y ∧ Frame a.tab (physical n) D x y := by
  have valid : editTag kind<7 := by
    cases kind with
    | rank => decide
    | retire col => cases col <;> decide
  obtain ⟨_,z,j,eq,_⟩ := PortEditLedger.run a n b h
  have serve (y : Tape F) (f : Same x y) (p : Buffer a.tab s (physical n) (width n) D y) :
      ∃ u, Runs (branch a (editTag kind)) y u (StencilEdit.fee a (physical n) (width n) j) ∧
        Buffer a.tab z (physical n) (width n) D u ∧ Frame a.tab (physical n) D y u ∧ True := by
    obtain ⟨u,z',j',eq',e,l,r⟩ := PortEditLedger.run a n p (editMove h f)
    rw [eq] at eq'
    cases eq'
    rw [editBranch]
    exact ⟨u,e,l,r,trivial⟩
  obtain ⟨y,e,l,r,_⟩ := route a n b valid tag (fun _ => True) serve (fun _ _ _ _ => trivial)
  exact ⟨y,z,j,eq,e,l,r⟩

theorem rank (b : Buffer a.tab s (physical n) (width n) D x)
    (h : StencilRankWrite.Arguments x u v (physical n) (width n)) (tag : x.ix 17=1) :
    ∃ y z j, tick (width n) s (.rank u v)=some (z,j) ∧
      Runs (cmd a) x y (StencilEdit.fee a (physical n) (width n) j+18) ∧
      Buffer a.tab z (physical n) (width n) D y ∧ Frame a.tab (physical n) D x y :=
  edit a n b (.rank h) tag

theorem reset (b : Buffer a.tab s (physical n) (width n) D x) (tag : x.ix 17=4) :
    ∃ y, Runs (cmd a) x y (StencilBufferIO.fee a (physical n)+18) ∧
      Buffer a.tab (FiveStore.reset s) (physical n) (width n) D y ∧
      Frame a.tab (physical n) D x y := by
  have serve (y : Tape F) (_ : Same x y) (p : Buffer a.tab s (physical n) (width n) D y) :
      ∃ u, Runs (branch a 4) y u (StencilBufferIO.fee a (physical n)) ∧
        Buffer a.tab (FiveStore.reset s) (physical n) (width n) D u ∧
        Frame a.tab (physical n) D y u ∧ True := by
    obtain ⟨u,e,l,r⟩ := StencilBufferIO.explicit a (padded n) p
    exact ⟨u,e,l,r,trivial⟩
  obtain ⟨y,e,l,r,_⟩ := route a n b (by decide : 4<7) tag (fun _ => True) serve
    (fun _ _ _ _ => trivial)
  exact ⟨y,e,l,r⟩

theorem graftBranch (col : Bool) : branch a (graftTag col)=StencilShearLoop.cmd a.tab col := by
  cases col <;> rfl

theorem graft (b : Buffer a.tab s (physical n) (width n) D x)
    (args : StencilShearLoop.Args x (physical n) D d r H)
    (ok : FiveStore.step s (StencilGraft.op F col d r H)=some z) (tag : x.ix 17=graftTag col) :
    ∃ y, Runs (cmd a) x y (StencilShearLoop.fee a.tab (width n) H.length+18) ∧
      Buffer a.tab z (physical n) (width n) D y ∧ Frame a.tab (physical n) D x y := by
  have valid : graftTag col<7 := by cases col <;> decide
  have serve (y : Tape F) (f : Same x y) (p : Buffer a.tab s (physical n) (width n) D y) :
      ∃ u, Runs (branch a (graftTag col)) y u (StencilShearLoop.fee a.tab (width n) H.length) ∧
        Buffer a.tab z (physical n) (width n) D u ∧ Frame a.tab (physical n) D y u ∧ True := by
    obtain ⟨u,_,e,l,r⟩ := StencilShearLoop.run p (capacity n)
      (graftMove (StencilShearOne.big b) args f) ok
    rw [graftBranch]
    exact ⟨u,e,l,r,trivial⟩
  obtain ⟨y,e,l,r,_⟩ := route a n b valid tag (fun _ => True) serve (fun _ _ _ _ => trivial)
  exact ⟨y,e,l,r⟩

#print axioms route
#print axioms read
#print axioms rank
#print axioms reset
#print axioms graft
end PortDispatch
