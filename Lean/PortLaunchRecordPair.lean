import PortLaunchRecords
namespace PortLaunch.Records
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart

variable {F P : Type} {x y z : Ctrl F P} {p N k d i : Nat}

theorem Cursor.word (c : Cursor p N x y k d i) (before : k<N) :
    Cursor p N x (putWord y (y.index 18) (y.index 17) (tag k)) (k+1) d i := by
  rw [c.dest,c.price]
  let z := putWord y (p+k) (16+N+k) (tag k)
  have hi := c.high
  have lo := c.low
  have same (l : Nat) (a : l≠17) (b : l≠18) (e : l≠22) :
      z.index l = (if l=p+k then tag k else y.index l) := by
    simp only [z,putWord,setI,setV,put,ite_eq_right a,ite_eq_right b,ite_eq_right e]
  have low (l : Nat) (a : l≠17) (b : l≠18) (e : l≠22) (m : l<27) :
      z.index l = y.index l := (same l a b e).trans (ite_eq_right (by omega))
  change Cursor p N x z (k+1) d i
  refine ⟨?_,?_,hi,lo,(low 1 (by decide) (by decide) (by decide) (by decide)).trans c.width,?_,?_,
    (low 19 (by decide) (by decide) (by decide) (by decide)).trans c.block,
    (low 20 (by decide) (by decide) (by decide) (by decide)).trans c.label,?_,
    (low 23 (by decide) (by decide) (by decide) (by decide)).trans c.base⟩
  · unfold z putWord
    repeat' apply Frame.set (ok:=by omega)
    apply Frame.price _ (by omega) (by omega)
    exact c.frame.set (by omega) _
  · intro l m
    have key := same (p+l) (by omega) (by omega) (by omega)
    have v : z.value (p+l) = if p+l=p+k then y.value (16+N+k) else y.value (p+l) := rfl
    rw [key,v]
    by_cases e : l=k
    · subst l
      rw [ite_eq_left rfl,ite_eq_left rfl]
      exact ⟨rfl,c.frame.val _ (by omega)⟩
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact c.known _ (by omega)
  · rfl
  · rfl
  exact congrArg Nat.succ c.step

theorem Cursor.up (c : Cursor p N x y k d i) :
    Cursor p N x (setI y 20 (y.index 20+1)) k d (i+1) := by
  have lo := c.low
  exact ⟨c.frame.set (by omega) _,fun l m =>
    ⟨(set_ne _ _ (by omega)).trans (c.known l m).1,(c.known l m).2⟩,c.high,lo,
    c.width,c.price,c.dest,c.block,congrArg Nat.succ c.label,c.step,c.base⟩

theorem Cursor.next (c : Cursor p N x y k d i) :
    Cursor p N x (setI y 19 (y.index 19+1)) k (d+1) i := by
  have lo := c.low
  exact ⟨c.frame.set (by omega) _,fun l m =>
    ⟨(set_ne _ _ (by omega)).trans (c.known l m).1,(c.known l m).2⟩,c.high,lo,
    c.width,c.price,c.dest,congrArg Nat.succ c.block,c.label,c.step,c.base⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem Cursor.writeRun (sc : Scalars P) (u : Input F P) (c : Cursor p N x y k d i)
    (before : k<N) {s : Nat} (eq : y.index s=tag k) :
    ∃ z, Runs sc u (write s) y z 6 ∧ Cursor p N x z (k+1) d i := by
  have := c.low
  have := c.high
  have r := writeOk sc u y s (by rw [c.dest];omega) (by rw [c.price,c.dest];omega)
  rw [eq] at r
  exact ⟨_,r,c.word before⟩

def pair := write 19 ;;ₚ write 20 ;;ₚ block [.inc 20] ;;ₚ
  write 19 ;;ₚ write 20 ;;ₚ block [.inc 20] ;;ₚ block [.inc 19]

theorem Cursor.pairRun (sc : Scalars P) (u : Input F P)
    (c : Cursor p N x y (4*k) (k+1) (2*k)) (before : 4*k+3<N) :
    ∃ z, Runs sc u pair y z 27 ∧ Cursor p N x z (4*(k+1)) (k+1+1) (2*(k+1)) := by
  obtain ⟨y₁,r₁,a⟩ := c.writeRun sc u (s:=19) (by omega)
    (by rw [c.block,tag,ite_eq_left (by omega)];omega)
  obtain ⟨y₂,r₂,b⟩ := a.writeRun sc u (s:=20) (by omega)
    (by rw [a.label,tag,ite_eq_right (by omega)];omega)
  obtain ⟨y₃,r₃,d⟩ := b.up.writeRun sc u (s:=19) (by omega)
    (by rw [b.up.block,tag,ite_eq_left (by omega)];omega)
  obtain ⟨y₄,r₄,e⟩ := d.writeRun sc u (s:=20) (by omega)
    (by rw [d.label,tag,ite_eq_right (by omega)];omega)
  refine ⟨_,r₁.seq (r₂.seq ((straight sc u y₂ [.inc 20]).seq
    (r₃.seq (r₄.seq ((straight sc u y₄ [.inc 20]).seq
      (straight sc u _ [.inc 19])))))),?_⟩
  rw [Nat.mul_succ,Nat.mul_succ]
  exact e.up.next

#print axioms Cursor.word
#print axioms Cursor.up
#print axioms Cursor.next
#print axioms Cursor.writeRun
#print axioms Cursor.pairRun

end PortLaunch.Records
