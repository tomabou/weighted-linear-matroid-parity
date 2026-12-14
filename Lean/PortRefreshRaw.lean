import PortClockSweep

/-! Decode arbitrary unallocated words as idle except for exact records
0 and 1. This makes the same clock executable on sparse live rosters. -/
namespace PortRefresh.Raw
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open ParityPrice (Lex half)
open ParityGuard (Role)
open PortClockShift (code each changeOne Shifted Counter Span start openSweep readNext altered shift sweep)
open PortIndexPacket (price)
open PortLaunch.Records (ptr)
open TensorBlocks (Table)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x y z w : Ctrl F P} {u : Input F P} {sc : Scalars P} {δ : Lex P}
  {B T M p i j k : Nat}
variable {s : Nat → Role}

def decode (w : Nat) : Role := if w=1 then .plus else if w=0 then .minus else .idle

theorem decodeCode (r : Role) : decode (code r)=r := by cases r <;>rfl

theorem changeRaw (sc : Scalars P) (u : Input F P) (s : Role)
    (h : decode (x.index 14)=s) (one : x.index 15=1) (zero : x.index 16=0)
    (hi : 16≤x.index 13) :
    ∃ y,Runs sc u changeOne x y 10 ∧ Shifted x y s := by
  refine ⟨_,?_,altered sc s x hi⟩
  cases s
  · have h : x.index 14=1 := by unfold decode at h; split at h <;> grind
    exact (Runs.eq (h.trans one.symm) (straight sc u x (shift .plus)) _).mono (by decide)
  · have notOne : x.index 14≠1 := by intro e;simp [e,decode] at h
    have notZero : x.index 14≠0 := by intro e;simp [e,decode] at h
    exact (Runs.ne (by omega : x.index 14≠x.index 15)
      (Runs.ne (by omega : x.index 14≠x.index 16) (straight sc u x (shift .idle)) _) _).mono (by decide)
  have h : x.index 14=0 := by unfold decode at h; split at h <;> grind
  exact (Runs.ne (by omega : x.index 14≠x.index 15)
    (Runs.eq (h.trans zero.symm) (straight sc u x (shift .minus)) _) _).mono (by decide)

theorem next (sc : Scalars P) (u : Input F P) (h : Counter x y p B i s)
    (lo : 16≤p) (high : 17≤B) (label : decode (x.index (B+i))=s i) :
    ∃ z, Runs sc u each y z 13 ∧ Counter x z p B (i+1) s := by
  let w := after sc y readNext
  have lab : decode (w.index 14)=s i := by
    change decode (y.index (y.index 12))=_
    rw [h.atRole,h.keep _ (by omega),label]
  have addr : w.index 13=ptr p i := h.atPoint
  have low : 16≤w.index 13 := by rw [addr];unfold ptr;omega
  obtain ⟨z,k,m⟩ := changeRaw sc u (s i) lab h.one h.zero low
  have idx (j) (v : j<11 ∨ 16<j) : z.index j=x.index j := by
    rw [m.kept _ (by omega)]
    simp [w,readNext,after,act,setI,put,show j≠14 by omega,show j≠12 by omega,
      show j≠11 by omega,h.keep j v]
  have stay (j) (a : j<ptr p i ∨ ptr p i+2≤j) : z.value j=y.value j :=
    m.val _ (by rw [addr];exact a)
  refine ⟨z,(straight sc u y readNext).seq k,⟨idx,?_,m.field.trans h.field,m.result.trans h.res,?_⟩,
    (m.kept _ (by decide)).trans (congrArg Nat.succ h.cursor),
    (m.kept _ (by decide)).trans (congrArg Nat.succ h.atRole),?_,
    (m.kept _ (by decide)).trans h.one,(m.kept _ (by decide)).trans h.zero⟩
  · intro j e
    exact (stay _ (by unfold ptr;omega)).trans (h.val _ (by omega))
  · intro j e
    by_cases a : j=i
    · subst j
      have eq := m.step
      rw [addr] at eq
      change price z (ptr p i)=ParityGuard.move (s i) (price y (ptr p i)) (price y 12) at eq
      have still (r) (k : r=ptr p i ∨ r=12) : price y r=price x r := by
        unfold price
        rw [h.val _ (by unfold ptr at k;omega),h.val _ (by unfold ptr at k;omega)]
      rw [eq,still _ (.inl rfl),still _ (.inr rfl)]
    have j₀ : price z (ptr p j)=price y (ptr p j) := by
      unfold price
      rw [stay _ (by unfold ptr;omega),stay _ (by unfold ptr;omega)]
    exact j₀.trans (h.changed _ (by omega))
  rw [m.next,addr]
  unfold ptr;omega

theorem sweepRun (sc : Scalars P) (u : Input F P) (s : Nat → Role)
    (pt : x.index 23=p) (dest : x.index 36=B) (size : x.index 35=M)
    (lo : 16≤p) (high : 17≤B) (labels : ∀ i,i<M → decode (x.index (B+i))=s i) :
    ∃ y,Runs sc u PortClockShift.sweep x y (15*M+6) ∧ Span x y p M s := by
  have f := start sc s x
  rw [pt,dest] at f
  obtain ⟨y,k,a⟩ := iterate (sc:=sc) (u:=u) (n:=M) (k:=13) (d:=.le 35 11)
    (body:=each) (fun i y => Counter x y p B i s) f
    (fun i lt _ h=>⟨by rw [test,h.cursor,h.keep _ (by decide),size];omega,
      next sc u h lo high (labels i lt)⟩)
    (fun _ h=>by rw [test,h.cursor,h.keep _ (by decide),size];omega)
  exact ⟨y,((straight sc u x openSweep).seq k).mono (by change 5+_≤_;omega),a.toSpan⟩

#print axioms decodeCode
#print axioms changeRaw
#print axioms next
#print axioms sweepRun

end PortRefresh.Raw
