import PortRecordReserve

/-! Wire all concrete registers for the heap sort using only the
affine counters, the caller's two input endpoints, and the known base. -/
namespace PortRecordScale
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart PortRecordArena
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

def pins (l r : Nat) : List Atom :=
  [.mov 59 87,.mov 60 87,.mov 61 97,.mov 62 97,.inc 62,.mov 63 62,.inc 63,
   .mov 66 70,.dec 66,.dec 66,.dec 66,.dec 66,.lit 64 0,
   .mov 73 23,.dec 71,.dec 72,.dec 72,.dec 72,.dec 72,
   .mov 83 97,.lit 84 0,.mov 85 74,.mov 86 97,.dec 87,
   .mov 88 70,.mov 89 74,.lit 90 0,.mov 92 l,.mov 93 r]

def preload (l r : Nat) := program ;;ₚ lanes ;;ₚ block (pins l r)

variable {F P : Type} {x y z : Ctrl F P} {n l r : Nat} {xs : List Nat}
  [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P}

omit [DecidableEq F] [DecidableLE P] in
theorem pinsLocal (sc : Scalars P) (y : Ctrl F P) (l r : Nat) :
    Local y (after sc y (pins l r)) := by
  simp only [pins,after,act]
  repeat' apply Local.set (ok:=by decide)
  exact .same _

omit [DecidableEq F] [DecidableLE P] in
theorem leftPin (sc : Scalars P) (y : Ctrl F P) (l r : Nat) (a : l<59) :
    (after sc y (pins l r)).index 92=y.index l := by
  have low (i : Nat) (h : 59≤i) : l≠i := by omega
  simp [pins,after,act,setI,put,low _ (by decide : 59≤59),low _ (by decide : 59≤60),
    low _ (by decide : 59≤61),low _ (by decide : 59≤62),low _ (by decide : 59≤63),
    low _ (by decide : 59≤64),low _ (by decide : 59≤66),low _ (by decide : 59≤71),
    low _ (by decide : 59≤72),low _ (by decide : 59≤73),low _ (by decide : 59≤83),
    low _ (by decide : 59≤84),low _ (by decide : 59≤85),low _ (by decide : 59≤86),
    low _ (by decide : 59≤87),low _ (by decide : 59≤88),low _ (by decide : 59≤89),
    low _ (by decide : 59≤90)]

omit [DecidableEq F] [DecidableLE P] in
theorem rightPin (sc : Scalars P) (y : Ctrl F P) (l r : Nat) (a : r<59) :
    (after sc y (pins l r)).index 93=y.index r := by
  have low (i : Nat) (h : 59≤i) : r≠i := by omega
  simp [pins,after,act,setI,put,low _ (by decide : 59≤59),low _ (by decide : 59≤60),
    low _ (by decide : 59≤61),low _ (by decide : 59≤62),low _ (by decide : 59≤63),
    low _ (by decide : 59≤64),low _ (by decide : 59≤66),low _ (by decide : 59≤71),
    low _ (by decide : 59≤72),low _ (by decide : 59≤73),low _ (by decide : 59≤83),
    low _ (by decide : 59≤84),low _ (by decide : 59≤85),low _ (by decide : 59≤86),
    low _ (by decide : 59≤87),low _ (by decide : 59≤88),low _ (by decide : 59≤89),
    low _ (by decide : 59≤90),low _ (by decide : 59≤92)]

omit [DecidableEq F] [DecidableLE P] in
theorem Source.pinned (b : Source x n l r xs) (q : Offset x y (width n) (width n))
    (sc : Scalars P) :
    (zone n x).Begin (after sc y (pins l r)) xs ∧
      (after sc y (pins l r)).index 85=(zone n x).endKey := by
  have root := q.keep 97 (by decide)
  have payload := q.keep 23 (by decide)
  have L := (leftPin sc y l r b.left).trans (q.keep l (.inl b.left))
  have U := (rightPin sc y l r b.right).trans (q.keep r (.inl b.right))
  have out : (after sc y (pins l r)).index 85=(zone n x).endKey :=
    q.endKey.trans (stop n x).symm
  have pos : 1≤width n := Nat.pow_pos (by decide)
  refine ⟨⟨⟨b.separated,
    ⟨q.table,q.table,root,congrArg Nat.succ root,congrArg (fun a => a+2) root,?_,rfl⟩,
    payload,q.keys,?_,?_,out,root,rfl,Nat.le_of_eq out.symm,root,?_⟩,
    q.keys,out,rfl,?_,?_,?_,?_,b.ordered,fun _ h => b.sizeOK h⟩,out⟩
  · change y.index 70-1-1-1-1=x.index 97+4*width n+4+8*(width n-1)
    rw [q.keys];omega
  · change y.index 71-1=x.index 97+(2^(log n+1)-1)
    rw [q.leaf,Nat.pow_succ]
    change x.index 97+2*width n-1=x.index 97+(width n*2-1)
    omega
  · change y.index 72-1-1-1-1=x.index 97+4*width n+4*(width n-1)
    rw [q.parent];omega
  · rw [costSpan]
    change y.index 87-1=x.index 97+(4*width n-1)
    rw [q.table];omega
  · rw [L];exact b.low
  · rw [U];exact b.high
  · rw [L,U];exact b.length
  rw [L]
  have lo := b.low
  have preserved := q.toLocal.join (pinsLocal sc y l r)
  exact b.block.copy (fun _ _ _ => preserved.keep _ (by omega))

theorem launch (b : Source x n l r xs) :
    ∃ y, Runs sc u (preload l r) x y (64*width n+36) ∧ Local x y ∧
      (zone n x).Begin y xs ∧ y.index 85=(zone n x).endKey := by
  obtain ⟨a,r₁,f⟩ := run (sc:=sc) (u:=u) b.dim b.positive
  obtain ⟨c,r₂,g⟩ := fill (sc:=sc) (u:=u) f
  exact ⟨_,(r₁.seq (r₂.seq (straight sc u c (pins l r)))).mono
    (by change 17*width n+(47*width n+7+29)≤_;omega),
    g.toLocal.join (pinsLocal sc c l r),b.pinned g sc⟩

#print axioms pinsLocal
#print axioms leftPin
#print axioms rightPin
#print axioms Source.pinned
#print axioms launch

end PortRecordScale
