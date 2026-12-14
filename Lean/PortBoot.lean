import PortPad

/-!
Connecting the actually loaded field bank to the v0.3 representation
predicate, not just to an abstract specification of a work tape.
-/
namespace PortController
open Lean.Grind ParityCode ParityMachine ParityRectRun
open SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

variable {F P : Type}
def nonbasis (u : Input F P) := ends (ordinary u) ++ dc (units u)

section Names
variable (u : Input F P)

theorem names (even : u.m % 2 = 0) : ∀ y ∈ nonbasis u, y < span u ∧ y ∉ roots u := by
  intro y hy
  rw [nonbasis,ordinaryLabels _ even] at hy
  rcases List.mem_append.mp hy with h | h
  · have := List.mem_range.mp h
    refine ⟨by unfold span; omega,fun h' => ?_⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h'
    unfold root at *
    omega
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have := List.mem_range.mp hj
    change root u j + 1 < span u ∧ root u j + 1 ∉ roots u
    refine ⟨by unfold span root; omega,fun h' => ?_⟩
    obtain ⟨i,_,eq⟩ := List.mem_map.mp h'
    unfold root at eq
    omega

theorem rootsRows : dr (units u) = roots u := by
  unfold dr units roots
  rw [List.map_map]
  rfl

theorem rootsLabels (k : Nat) :
    ends ((List.range k).map (fun i => (root u i, root u i + 1))) =
      List.range' (u.n+u.m) (2*k) := by
  induction k with
  | zero => simp [ends]
  | succ k ih =>
    rw [List.range_succ,List.map_append,ends_append,ih,
        show 2*(k+1) = 2*k+1+1 by omega,List.range'_1_concat,List.range'_1_concat]
    simp [root,ends,List.append_assoc,Nat.add_assoc]

theorem layout (even : u.m % 2 = 0) :
    (roots u ++ nonbasis u).Perm (List.range (span u)) := by
  have h := arrange [] (ordinary u) (units u)
  rw [rootsRows] at h
  simp only [ends,List.nil_append] at h
  unfold nonbasis
  apply h.trans
  rw [ordinaryLabels u even, units, rootsLabels]
  rw [List.range_eq_range',List.range_eq_range']
  have g := List.range'_append_1 (s:=0) (m:=u.n+u.m) (n:=2*u.m)
  rw [Nat.zero_add] at g
  rw [g,show u.n+u.m+2*u.m = span u by unfold span; omega]

end Names

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable (tail : Program) (sc : Scalars P) {u : Input F P} {x : Ctrl F P} {i : Nat}

theorem loadRow (h : AtRow sc u x i) (hi : i < u.m) :
    ∃ y t, Segment (runL tail sc u) x y t ∧ t ≤ 9*u.g+10*u.m+10 ∧ AtRow sc u y (i+1) := by
  obtain ⟨a,p,ha⟩ := beginRow tail sc h hi
  obtain ⟨b,q,hb⟩ := inputRow tail sc ha hi u.g (Nat.zero_add _)
  obtain ⟨c,r,hc⟩ := beginPad tail sc hb
  obtain ⟨d,t,s,ht,hd⟩ := padLoop tail sc hc hi u.m (Nat.zero_add _)
  obtain ⟨e,v,he⟩ := finishPad tail sc hd
  exact ⟨_,_,join p (join q (join r (join s v))),by omega,he⟩

theorem loadRows (h : AtRow sc u x i) (k : Nat) (hk : i+k=u.m) :
    ∃ y t, Segment (runL tail sc u) x y t ∧ t ≤ k*(9*u.g+10*u.m+10)+1 ∧
      y.pc = 63 ∧ Frame sc u y ∧ Fill u y.field u.m 0 ∧ y.index 6 = u.m * span u := by
  induction k generalizing i x with
  | zero =>
    rw [Nat.add_zero] at hk
    subst i
    have hm : x.index 0 = u.m := h.frame.height
    have e : runL tail sc u x = .step (jump x 63) := by
      simp [runL,step,code,program,loader,List.getD,decode,Adr.atReg,h.pc,h.row,hm,jump]
    exact ⟨_,1,.go e (.stay _),by omega,rfl,h.frame.keep rfl rfl rfl rfl rfl rfl,h.data,h.ptr⟩
  | succ k ih =>
    obtain ⟨a,t,p,ht,ha⟩ := loadRow tail sc h (by omega)
    obtain ⟨b,s,q,hs,hb⟩ := ih (i:=i+1) ha (by omega)
    rw [Nat.succ_mul]
    exact ⟨_,_,join p q,by omega,hb⟩

structure Loaded (u : Input F P) (x : Ctrl F P) : Prop where
  pc : x.pc = 63
  frame : Frame sc u x
  endPtr : x.index 6 = u.m * span u
  data : Fill u x.field u.m 0
  partition : (roots u ++ nonbasis u).Perm (List.range (span u))
  basis : Basis (augmented u) u.rows (roots u)
  represented : Represents (augmented u) u.rows (roots u) (nonbasis u)
    [] [] (reindex u x.field) (fun _ _ => 0)

theorem load (legal : u.Legal) (even : u.m % 2 = 0) (h : Entry sc u x) :
    ∃ y t, Segment (runL tail sc u) x y t ∧ t ≤ 32*u.m*u.n ∧ Loaded sc u y := by
  obtain ⟨a,p,ha⟩ := beginLoader tail sc h
  obtain ⟨b,t,q,ht,pc,fr,mem,ptr⟩ := loadRows tail sc ha u.m (Nat.zero_add _)
  refine ⟨b,_,join p q,?_,pc,fr,ptr,mem,layout u even,initBasis u,
    mem.represents (names u even)⟩
  have hm := legal.1
  have hn := legal.2.1
  have hrow : 9*u.g+10*u.m+10 ≤ 28*u.n := by unfold Input.n at *; omega
  have htotal := Nat.mul_le_mul_left u.m hrow
  have hpos := Nat.mul_pos hm (Nat.lt_of_lt_of_le hm hn)
  rw [← Nat.mul_assoc u.m 28 u.n,Nat.mul_comm u.m 28,Nat.mul_assoc] at htotal
  rw [Nat.mul_assoc 32]
  omega

theorem boot (legal : u.Legal) (even : u.m % 2 = 0) :
    ∃ y t, Segment (runL tail sc u) u.start y t ∧
      t ≤ 32*u.m*u.n + (6*(u.m/2)+7*u.g+10) ∧ Loaded sc u y := by
  obtain ⟨x,p,a,hp,hx⟩ := startup (loader tail) sc even
  obtain ⟨y,q,b,hq,hy⟩ := load tail sc legal even hx
  exact ⟨_,_,join a b,by omega,hy⟩

#print axioms layout
#print axioms boot
end PortController

