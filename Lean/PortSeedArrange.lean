import PortSeedArms

/-! The four frozen banks and the new raw lane area are nonoverlapping.
Board here describes the actual uncut stage, not a logical queue in
which costs or invisibility of first contacts have been assumed. -/
namespace PortSeedPair
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortRecordArena (Zone)
open PortRecordScale (width zone Source)
set_option maxHeartbeats 1500000

variable {F P : Type} {x y z : Ctrl F P} {n R i j k p : Nat} {xs ys : List Nat}

def floor (n R : Nat) := R+24*(64*n)
def area (n R p : Nat) : Zone :=
  ⟨p,floor n R,floor n R+4*width n,floor n R+12*width n,PortRecordScale.log n⟩

structure Plan (x : Ctrl F P) (n R p : Nat) (xs ys : List Nat) : Prop where
  rows : Source x n 27 28 xs
  cols : Source x n 29 30 ys
  alloc : x.index 97=floor n R
  pointer : x.index 23=p
  low : 101≤R
  size : xs.length+ys.length≤4*n

structure Board (y : Ctrl F P) (n R p : Nat) (xs ys : List Nat) : Prop where
  cache : Cache (area n R p) y
  seeded : Rows y (area n R p) (fun d r => y.index (cell R n d r)) xs ys
  capacity : 2*(xs.length+ys.length)≤(area n R p).size
  bound : (area n R p).Q+12*(xs.length+ys.length)≤R+29*(64*n)

theorem Plan.areaEq (h : Plan x n R p xs ys) : zone n x=area n R p := by
  unfold zone area
  rw [h.pointer,h.alloc]

theorem Plan.space (h : Plan x n R p xs ys) :
    2*(xs.length+ys.length)≤(area n R p).size ∧
    (area n R p).Q+12*(xs.length+ys.length)≤R+29*(64*n) := by
  have l := h.size
  obtain ⟨lo,up⟩ := PortRecordScale.extent h.rows.positive
  rw [←h.areaEq,PortRecordScale.size]
  change _ ∧ x.index 97+12*width n+12*(xs.length+ys.length)≤_
  rw [h.alloc]
  unfold floor;omega

theorem Plan.live (h : Plan x n R p xs ys)
    (b : Frame x y (floor n R) (area n R p).Q fixed)
    (pos : y.index 70=(area n R p).Q) :
    Strip y (8*n) true xs ∧ Strip y (8*n) false ys := by
  have next {l r} {row : Bool} {u : List Nat}
      (a : Source x n l r u) (left : l=beginReg row) (right : r=stopReg row) :
      Strip y (8*n) row u := by
    subst l r
    have lt : beginReg row<50 := by cases row <;> decide
    have rt : stopReg row<50 := by cases row <;> decide
    have low := a.low
    have high := a.high
    have size := a.length
    rw [h.alloc] at high
    have min : floor n R≤(area n R p).Q := Nat.le_add_right _ _
    have l := b.keep _ (.inl (Nat.lt_trans lt (by decide))) (by omega)
    have r := b.keep _ (.inl (Nat.lt_trans rt (by decide))) (by omega)
    refine ⟨?_,by omega,by omega,by omega,fun i m=>Nat.le_of_lt (a.small _ m),a.ordered⟩
    rw [l]
    exact a.block.copy (fun i k e => b.keep _ (by unfold fixed;omega) (by omega))
  exact ⟨next h.rows rfl rfl,next h.cols rfl rfl⟩

theorem cellLow (hn : 0<n) (direct row : Bool) : cell R n direct row<floor n R := by
  cases direct <;> cases row <;> simp [cell,PortRecordBank.start,PortRecordBank.top,floor] <;> omega

def plant := init ;;ₚ roots ;;ₚ sweep

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem plantRun (sc : Scalars P) (u : Input F P) (h : Plan x n R p xs ys) :
    ∃ y, Runs sc u plant x y (75*(64*n)) ∧
      Frame x y (floor n R) (R+29*(64*n)) fixed ∧ Board y n R p xs ys := by
  obtain ⟨a,g,e,k⟩ := initRun (sc:=sc) (u:=u) h.rows
  rw [h.areaEq] at e k
  have f : (area n R p).R=floor n R := rfl
  rw [f] at e
  have dim : a.index 1=64*n :=
    (e.keep 1 (.inl (by decide)) (by have := h.low;unfold floor;omega)).trans h.rows.dim
  have high : a.index 97=floor n R :=
    (e.keep 97 (.inr (by decide)) (by have := h.low;unfold floor;omega)).trans h.alloc
  obtain ⟨b,j,v,w⟩ := rootsRun sc u dim h.low high
  have fr : Frame x b (floor n R) (area n R p).Q fixed :=
    ⟨fun i l d => (v.keep i (by unfold fixed at l;omega)).trans (e.keep i l d),
      v.val.trans e.val,v.field.trans e.field,v.res.trans e.res⟩
  have preset : Preset (area n R p) b :=
    ⟨k.toCache.next (fun _ l _=>v.keep _ (by omega)),
      (v.keep 70 (by decide)).trans k.lane,(v.keep 71 (by decide)).trans k.start,
      (v.keep 72 (by decide)).trans k.desc⟩
  obtain ⟨s,t⟩ := h.live fr preset.lane
  have base : b.index 23=(area n R p).p :=
    (fr.keep 23 (.inl (by decide)) (by have := h.low;unfold floor;omega)).trans h.pointer
  obtain ⟨y,z,keep,lay⟩ := sweepRun sc u s t preset base
  have top : floor n R≤(area n R p).Q := Nat.le_add_right _ _
  have total := fr.join keep top (Nat.le_add_right _ _)
  have dst := h.space.2
  have tags : (fun d r => b.index (root d r))=(fun d r => y.index (cell R n d r)) := by
    funext d r
    have lo := cellHigh (n:=n) h.low d r
    have hi := cellLow (R:=R) h.rows.positive d r
    rw [w,total.keep _ (.inr (by omega)) (.inl hi),e.keep _ (.inr (by omega)) (.inl hi)]
  rw [tags] at lay
  refine ⟨y,(g.seq (j.seq z)).mono ?_,
    ⟨fun i m l=>total.keep i m (by omega),total.val,total.field,total.res⟩,
    ⟨preset.toCache.next (fun _ lo up=>keep.keep _ (.inr (by omega)) (.inl up)),
      lay,h.space.1,dst⟩⟩
  have := (PortRecordScale.extent h.rows.positive).2
  have := h.size
  omega

#print axioms Plan.areaEq
#print axioms Plan.space
#print axioms Plan.live
#print axioms cellLow
#print axioms plantRun

end PortSeedPair
