import PortChartGaugeOutput

/-! Actual rank-update vectors for the same-slot gauge. The pivot and
orientation are runtime values. No fresh endpoint or ambient rank change. -/
namespace StencilGaugeBuild
open Lean.Grind StencilCode StencilPort StencilRelink StencilShearScalar
  StencilPivotFrame StencilGaugeOutput
open RollCode (Tape)
open TensorBlocks (Table)
open FiveStore (Store eval)
open StencilPivotBuild (probe firstFee lookup price chargedRead)
open StencilClipLane (Bits)
open StencilGaugeLane (flags)

variable {F : Type} [Field F] [DecidableEq F] {s : Store F} {t : Table}
  {x y : Tape F} {N w D : Nat} {H : Nat→Bool}

def finish (t : Table) (rev : Bool) :=
  (save ;;ₜ StencilGaugePair.cmd t rev) ;;ₜ StencilPivotOutput.cmd
def cmd (t : Table) (rev : Bool) := probe t ;;ₜ finish t rev
def secondFee (t : Table) (N w : Nat) :=
  (3+StencilGaugePair.fee t N w)+StencilPivotOutput.fee N
def factor (t : Table) := 6*price t

theorem charged (t : Table) (hn : 0<N) (hw : 0<w) :
    firstFee t w+1+secondFee t N w ≤ factor t*(N*w) := by
  have high := StencilClipBuild.charged t hn hw
  unfold StencilClipBuild.factor StencilClipBuild.secondFee StencilClipPair.fee StencilClipPass.fee at high
  unfold factor secondFee StencilGaugePair.fee
  omega

omit [Field F] [DecidableEq F] in
theorem keep (ready : Bits x N H) (p : Preserve x y) : Bits y N H := by
  have a := ready.low
  have k := p.fixed 27 (by unfold Saved;decide)
  refine ⟨by rw [k];exact a,?_⟩
  intro i hi
  rw [k,p.fixed _ (by unfold Saved;omega),ready.data _ hi]

theorem build (rev : Bool) (ready : Bits x N (flags H rev)) (b : Buffer t s N w D x)
    (room : N≤64*w*w) (hd : x.ix 22<N) (hr : x.ix 23<N)
    (pivot : x.mem 1=eval s (x.ix 22) (x.ix 23)) (nz : x.mem 1≠0) :
    ∃ y, Runs (finish t rev) x y (secondFee t N w) ∧
      Output t s N w D H rev (x.ix 22) (x.ix 23) x y := by
  obtain ⟨z,e,k,v⟩ := saveInv nz (lowFront b)
  have p := k.live b
  have d := k.fixed 22 (by unfold Saved;decide)
  have r := k.fixed 23 (by unfold Saved;decide)
  have inv : z.mem (z.ix 2)=(eval s (z.ix 22) (z.ix 23))⁻¹ := by
    rw [k.fixed 2 (by unfold Saved;decide),v,pivot,d,r]
  obtain ⟨u,g,f⟩ := StencilGaugePair.run rev (keep ready k) p room (by omega) (by omega) inv
  obtain ⟨y,a,q⟩ := StencilGaugeOutput.run p f
  rw [d,r] at q
  exact ⟨y,(e.seq g).seq a,Output.prepend (k.frame b) q⟩

theorem next (rev : Bool) (ready : Bits x N (flags H rev)) (b : Buffer t s N w D x)
    (room : N≤64*w*w) (hd : x.ix 22<N) (hr : x.ix 23<N)
    (e : Preserve x y) (val : y.mem 1=eval s (x.ix 22) (x.ix 23)) (nz : y.mem 1≠0) :
    ∃ z, Runs (finish t rev) y z (secondFee t N w) ∧
      Output t s N w D H rev (x.ix 22) (x.ix 23) x z := by
  have d := e.fixed 22 (by unfold Saved;decide)
  have r := e.fixed 23 (by unfold Saved;decide)
  obtain ⟨z,g,h⟩ := build rev (keep ready e) (e.live b) room (by omega) (by omega)
    (by rw [d,r];exact val) nz
  rw [d,r] at h
  exact ⟨z,g,Output.prepend (e.frame b) h⟩

theorem run (rev : Bool) (ready : Bits x N (flags H rev)) (b : Buffer t s N w D x)
    (room : N≤64*w*w) (hd : x.ix 22<N) (hr : x.ix 23<N) (nz : eval s (x.ix 22) (x.ix 23)≠0) :
    ∃ y, Runs (cmd t rev) x y (factor t*(N*w)) ∧
      Output t s N w D H rev (x.ix 22) (x.ix 23) x y := by
  obtain ⟨z,e,q,h⟩ := lookup b room hd hr
  obtain ⟨y,f,g⟩ := next rev ready b room hd hr q h (by rw [h];exact nz)
  have bound := charged t (Nat.lt_of_lt_of_le b.live.positive b.live.narrow) b.live.positive
  exact ⟨y,(e.seq f).mono (by omega),g⟩

#print axioms charged
#print axioms run
end StencilGaugeBuild

