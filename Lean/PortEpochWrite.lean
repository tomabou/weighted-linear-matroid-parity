import PortEpochVisible
import PortArmChain
import PeelArray
/-! Sparse walk materialization: frames and concrete append operations.
Index registers 22 (output length), 23 (next free cell). No array addition. -/

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

structure Same (x y : Ctrl F P) : Prop where
  field : y.field=x.field
  res : y.result=x.result
  prices : ∀ j, j<10 ∨ 15≤j → y.value j=x.value j

theorem Same.refl (x : Ctrl F P) : Same x x := ⟨rfl,rfl,fun _ _=>rfl⟩
theorem Same.trans (h : Same x y) (d : Same y z) : Same x z :=
  ⟨d.field.trans h.field,d.res.trans h.res,fun _ e=>(d.prices _ e).trans (h.prices _ e)⟩

structure Print (x y : Ctrl F P) (L : List Nat) (a b : Nat) : Prop extends Same x y where
  keep : ∀ j, j≠22 → j≠23 → j<a ∨ b≤j → j<x.index 23 ∨ y.index 23≤j → y.index j=x.index j
  put : Block y.index (x.index 23) L
  len : y.index 22=x.index 22+L.length
  endAt : y.index 23=x.index 23+L.length

theorem Print.refl (x : Ctrl F P) (a b : Nat) : Print x x [] a b :=
  ⟨Same.refl _,fun _ _ _ _ _=>rfl,True.intro,rfl,rfl⟩

theorem Print.empty (e : Same x y)
    (f : ∀ i, i<A ∨ B≤i ∨ i=22 ∨ i=23 → y.index i=x.index i) :
    Print x y [] A B :=
  ⟨e,fun _ _ _ w _=>f _ (by omega),True.intro,f _ (by omega),f _ (by omega)⟩

theorem Print.weaken (h : Print x y L A B) (a : q≤A) (b : B≤p) : Print x y L q p :=
  ⟨h.toSame,fun _ j k _ m=>h.keep _ j k (by omega) m,h.put,h.len,h.endAt⟩

theorem Print.table (h : Print x y L A B) (i : Nat) (large : 24≤i)
    (high : B≤i) (out : i<x.index 23 ∨ y.index 23≤i) :
    y.index i=x.index i := h.keep _ (by omega) (by omega) (.inr high) out

theorem Print.low (h : Print x y L A B) (lo : 128≤x.index 23)
    (i : Nat) (low : i<128) (ne : i≠22) (nf : i≠23) (e : i<A ∨ B≤i) :
    y.index i=x.index i := h.keep _ ne nf e (.inl (by omega))

theorem Print.join (h : Print x y L A B) (d : Print y z M A B)
    (lo : 128≤x.index 23) (hi : B≤128 := by decide) : Print x z (L++M) A B := by
  have u:=h.endAt
  have v:=d.endAt
  refine ⟨h.toSame.trans d.toSame,?_,?_,?_,?_⟩
  · intro i e f w t
    exact (d.keep i e f w (by omega)).trans (h.keep i e f w (by omega))
  · apply PeelArray.Block.join
    · exact h.put.copy (fun i l r=>d.table _ (by omega) (by omega) (.inl (by omega)))
    · rw [←u]; exact d.put
  · rw [d.len,h.len,List.length_append,Nat.add_assoc]
  · rw [v,u,List.length_append,Nat.add_assoc]

def push (i : Nat) := block [.save 23 i,.inc 23,.inc 22]

theorem pushRun (sc : Scalars P) (u : Input F P) (i : Nat) (lo : 128≤x.index 23) :
    ∃ y, Runs sc u (push i) x y 3 ∧ Print x y [x.index i] 128 128 ∧ y.value=x.value := by
  let z:=setI x (x.index 23) (x.index i)
  have s : z.index 23=x.index 23 := set_ne _ _ (by omega)
  let b:=setI z 23 (z.index 23+1)
  let c:=setI b 22 (b.index 22+1)
  have e : c.index 23=x.index 23+1 := by
    exact (set_ne b (d:=22) (r:=23) _ (by decide)).trans
      ((set_eq z 23 _).trans (congrArg (·+1) s))
  refine ⟨c,straight sc u x [.save 23 i,.inc 23,.inc 22],⟨⟨rfl,rfl,fun _ _=>rfl⟩,
    ?_,⟨?_,True.intro⟩,?_,e⟩,rfl⟩
  · intro j a d _ h
    unfold c b z
    rw [set_ne _ _ a,set_ne _ _ d,set_ne _ _ (by omega)]
  · unfold c b z
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
  · unfold c b z
    rw [set_eq,set_ne _ _ (by decide),set_ne _ _ (by omega)]
    rfl
#print axioms pushRun

end PortEpoch.Physical.Reader

