import WordFieldDual
namespace WordField.Gate
open Lean.Grind StencilCode StencilPivotFrame StencilQuiet ParityMachine StencilPort
open StencilRelink (Buffer)
open RollCode (Tape setI)
open TensorBlocks (Table)
open FiveStore (Store eval)
open StencilClipLane (Bits)
open StencilClipPatch (sign slot)
open StencilClipPass (slotFixed)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {s : Store F} {t : Table}
  {x y z : Tape F} {N w D : Nat} {H K : Nat→Bool} {rev border : Bool}

open StencilRankWrite (Arguments)
open StencilShearScalar
open StencilPivotBuild (probe firstFee lookup price chargedRead)
open StencilPivotOutput (Pointers pointers)

structure Output (t : Table) (s : Store F) (N w D : Nat) (H K : Nat→Bool) (rev border : Bool) (d r i j : Nat) (x y : Tape F) : Prop where
  buffer : Buffer t s N w D y
  frame : StencilRelink.Frame t N D x y
  args : Arguments y (left (eval s) H rev border d r i) (right (eval s) K rev border d r j) N w
  tag : y.ix 17=1

omit [DecidableEq F] in
theorem Output.prepend (b : StencilRelink.Frame t N D x y) (h : Output t s N w D H K rev border d r i j y z) :
    Output t s N w D H K rev border d r i j x z := ⟨h.buffer,b.trans h.frame,h.args,h.tag⟩

omit [DecidableEq F] in
theorem result (b : Buffer t s N w D x) (p : Streams s H K rev border x y N) (q : Pointers y z N) :
    Output t s N w D H K rev border (x.ix 22) (x.ix 23) (x.ix 28) (x.ix 29) x z := by
  have k : Kept x z (x.ix 2+1) (x.ix 2+1+N+N) :=
    ⟨fun _ h => (q.fixed _ h).trans (p.fixed _ h),fun i l h => by rw [q.mem,p.old _ l h]⟩
  have lo := lowFront b
  have size := b.live.factors.rightSpace
  have left : z.ix 7=x.ix 2+1 := q.left.trans (congrArg (fun v => v+1) p.front)
  have right : z.ix 8=x.ix 2+1+N := q.right.trans (congrArg (fun v => v+1+N) p.front)
  have keep : z.ix 3=x.ix 3 := k.fixed _ (by unfold Fixed;decide)
  refine ⟨k.live b (by omega),k.frame b (by omega),⟨?_,?_⟩,q.tag⟩
  · intro i l
    rw [left]
    exact ⟨⟨by omega,.inr (by omega)⟩,by rw [q.mem,p.left i l]⟩
  intro i l
  rw [right]
  exact ⟨⟨by omega,.inr (by omega)⟩,by rw [q.mem,p.right i l]⟩

theorem conclude (b : Buffer t s N w D x) (p : Streams s H K rev border x y N) :
    ∃ z, Runs StencilPivotOutput.cmd y z (StencilPivotOutput.fee N) ∧ Output t s N w D H K rev border (x.ix 22) (x.ix 23) (x.ix 28) (x.ix 29) x z := by
  have n : y.ix 1=N := (p.fixed _ (by unfold Fixed;decide)).trans b.live.factors.dim
  obtain ⟨z,e,h⟩ := pointers n
  exact ⟨z,e,result b p h⟩


def finish (t : Table) (rev border : Bool) :=
  (save ;;ₜ Gate.cmd t rev border) ;;ₜ StencilPivotOutput.cmd
def blockCmd (t : Table) (rev border : Bool) := probe t ;;ₜ finish t rev border
def secondFee (t : Table) (N w : Nat) :=
  (3+Gate.fee t N w)+StencilPivotOutput.fee N
def factor (t : Table) := 6*price t

theorem charged (t : Table) (hn : 0<N) (hw : 0<w) :
    firstFee t w+1+secondFee t N w ≤ factor t*(N*w) := by
  have bound := chargedRead t hw
  have high := Nat.mul_le_mul_left N bound
  have count := Nat.le_mul_of_pos_left (StencilRawRead.cost t w) hn
  rw [factor,Nat.mul_assoc 6,Nat.mul_left_comm (price t) N]
  unfold firstFee secondFee Gate.fee StencilClipPass.fee StencilClipLane.fee
    StencilClipLane.bodyFee StencilPivotOutput.fee
  simp only [Nat.mul_add, Nat.mul_comm N 2, Nat.mul_comm N 3,Nat.mul_comm N 11,
    Nat.mul_comm N 30] at high ⊢
  omega


theorem keep (ready : Ready N H K x) (p : Preserve x y) : Ready N H K y := by
  let z := {x with ix:=y.ix}
  have f : Kept x z 0 0 :=
    ⟨fun i h=>p.fixed _ (by unfold Saved;unfold Fixed at h;omega),fun _ _ _=>rfl⟩
  have g:=ready.keep f
  exact ⟨⟨g.bits.low,g.bits.data⟩,⟨g.alt.low,g.alt.data⟩,g.row,g.col⟩
theorem build (rev border : Bool) (ready : Ready N H K x) (b : Buffer t s N w D x)
    (room : N≤64*w*w) (hd : x.ix 22<N) (hr : x.ix 23<N)
    (pivot : x.mem 1=eval s (x.ix 22) (x.ix 23)) (nz : x.mem 1≠0) :
    ∃ y, Runs (finish t rev border) x y (secondFee t N w) ∧
      Output t s N w D H K rev border (x.ix 22) (x.ix 23) (x.ix 28) (x.ix 29) x y := by
  obtain ⟨z,e,k,v⟩ := saveInv nz (lowFront b)
  have p := k.live b
  have d := k.fixed 22 (by unfold Saved;decide)
  have r := k.fixed 23 (by unfold Saved;decide)
  have inv : z.mem (z.ix 2)=(eval s (z.ix 22) (z.ix 23))⁻¹ := by
    rw [k.fixed 2 (by unfold Saved;decide),v,pivot,d,r]
  obtain ⟨u,g,f⟩ := Gate.run rev border (keep ready k) p room (by omega) (by omega) inv
  obtain ⟨y,a,q⟩ := conclude p f
  rw [d,r,k.fixed 28 (by unfold Saved;decide),k.fixed 29 (by unfold Saved;decide)] at q
  exact ⟨y,(e.seq g).seq a,Output.prepend (k.frame b) q⟩

theorem next (rev border : Bool) (ready : Ready N H K x) (b : Buffer t s N w D x)
    (room : N≤64*w*w) (hd : x.ix 22<N) (hr : x.ix 23<N)
    (e : Preserve x y) (val : y.mem 1=eval s (x.ix 22) (x.ix 23)) (nz : y.mem 1≠0) :
    ∃ z, Runs (finish t rev border) y z (secondFee t N w) ∧
      Output t s N w D H K rev border (x.ix 22) (x.ix 23) (x.ix 28) (x.ix 29) x z := by
  have d := e.fixed 22 (by unfold Saved;decide)
  have r := e.fixed 23 (by unfold Saved;decide)
  obtain ⟨z,g,h⟩ := build rev border (keep ready e) (e.live b) room (by omega) (by omega)
    (by rw [d,r];exact val) nz
  rw [d,r,e.fixed 28 (by unfold Saved;decide),e.fixed 29 (by unfold Saved;decide)] at h
  exact ⟨z,g,Output.prepend (e.frame b) h⟩

theorem form (rev border : Bool) (ready : Ready N H K x) (b : Buffer t s N w D x)
    (room : N≤64*w*w) (hd : x.ix 22<N) (hr : x.ix 23<N) (nz : eval s (x.ix 22) (x.ix 23)≠0) :
    ∃ y, Runs (blockCmd t rev border) x y (factor t*(N*w)) ∧
      Output t s N w D H K rev border (x.ix 22) (x.ix 23) (x.ix 28) (x.ix 29) x y := by
  obtain ⟨z,e,q,h⟩ := lookup b room hd hr
  obtain ⟨y,f,g⟩ := next rev border ready b room hd hr q h (by rw [h];exact nz)
  have bound := charged t (Nat.lt_of_lt_of_le b.live.positive b.live.narrow) b.live.positive
  exact ⟨y,(e.seq f).mono (by omega),g⟩


#print axioms form
end WordField.Gate
