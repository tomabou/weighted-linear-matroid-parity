import WordFieldMetadata
/-! Whole search phase with clock read reserves included. Only remaining
clock price is the host's bookkeeping tax per miss, not the field probe. -/
namespace WordRAM.FieldCPU
open Lean.Grind Ordinary Native ParityCode ParityPrice ForestLine.Executable
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative WordRelative.Source
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open FiveStore (Op)
open WordOrbit.Address (advance fresh)
open RollKernel (Recipe)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f k top allowance renew j reads host : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {weights : Ix b→ Word b} {prog : List Code}
  {S T : FiveStore.Store F} {es : List (Op F)} {name : Nat→Nat}
  {a : Recipe .rect (2*k) (4*k+1)} {tab : TensorBlocks.Table}
  {x y : Sheet F P} {D E : PortLedger.Record} {v : Ready sc u x}
  {g : Bill} {r : WordAudit.Tick F P} {m : Slip} {δ : Lex P}
  {s : Machine b f} {inv : Invoice F P} {ls : List (Invoice F P)} {c : Cursor sc u}

variable {L : Layout F P b f} {bs : List Bill} {ts : List (WordAudit.Tick F P)}
  {tax : Nat} (K : Metadata tab a C weights prog sc u allowance tax L)

include K in
theorem Metadata.chain (ch : Chain v D y E bs ts ls)
    (on : Enabled tab sc u x) (tr : Tracked u x D) (busy : 0 < x.debt u)
    (safe : Safe sc u x) (s : Machine b f) (rep : (L.packed u).view u.n x s) :
    ∃ t p, ((t=s ∧ p=0) ∨ Run C (env C u weights) prog s (.step t) p) ∧
      Enabled tab sc u y ∧ (L.packed u).view u.n y t ∧
      p+(L.credit a u.n y t+clockBank a u tax y)≤L.credit a u.n x s+clockBank a u tax x+
      (allowance+rate a u.n+4*prep a u.n+clockPrice a u tax)*slots ls := by
  induction ch generalizing s with
  | stop _ _ =>
    exact ⟨s,0,.inl ⟨rfl,rfl⟩,on,rep,by simp [slots,clocks,covered,exposed,marked]⟩
  | @cons x v D y z E G g bs r ts m ls δ step paid issue act fee flux _ ih =>
    obtain ⟨t,p,op,hp,fee1⟩ := K.tick on tr busy safe step paid issue act fee flux s rep
    have live : 0 < y.debt u := by unfold Sheet.debt; rw [paid.basis]; exact busy
    obtain ⟨w,q,rest,last,done,fee2⟩ := ih (on.move step) paid.next live (safe.event paid.event) t hp
    rw [slots_cons,Nat.mul_add]
    refine ⟨w,p+q,.inr ?_,last,done,by omega⟩
    rcases rest with ⟨rfl,rfl⟩ | next
    · exact op
    exact op.append next


def full (a : Recipe .rect (2*k) (4*k+1)) (u : Input F P) (ls : List (Invoice F P)) :=
  clockBoundary a u 0+(rate a u.n+4*prep a u.n+clockPrice a u 0)*slots ls

def extras (u : Input F P) (ls : List (Invoice F P)) :=
  36*(grand u)^2+18*grand u*slots ls

theorem fullPower (legal : u.Legal) (ph : Phase c ls) (a : Recipe .rect (2*k) (4*k+1)) :
    (full a u ls)^(2*k)≤(110*coeff a)^(2*k)*u.n^(5*k+1) := by
  have sz:=(WordAudit.sizes legal).2.1
  have ln : slots ls≤3*physical u.n := by
    have h:=ph.bound
    unfold slots; omega
  have p : prep a u.n ≤ 4*rate a u.n := by
    have h:=prep_le a (Nat.lt_of_lt_of_le legal.1 legal.2.1)
    rw [Nat.mul_assoc 4] at h
    unfold rate;omega
  have q : clockPrice a u 0≤rate a u.n := by
    simp only [clockPrice,Nat.zero_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show 18*grand u≤48*physical u.n by omega))
      (Nat.le_add_left _ _)
  have h : clockBoundary a u 0≤ physical u.n*rate a u.n := by
    simp only [clockBoundary,Nat.zero_add]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ q)
    rw [clockPrice,Nat.zero_add,←Nat.mul_assoc,Nat.pow_two,←Nat.mul_assoc,
      Nat.mul_left_comm (physical u.n) 18]
    apply Nat.mul_le_mul_right
    rw [←Nat.mul_assoc 18]
    exact Nat.mul_le_mul_right _ (by omega)
  have e : full a u ls≤55*(physical u.n*rate a u.n) := by
    have w : rate a u.n+4*prep a u.n+clockPrice a u 0≤18*rate a u.n := by omega
    apply Nat.le_trans (Nat.add_le_add h (Nat.mul_le_mul w ln))
    rw [show 18*rate a u.n*(3*physical u.n)=18*3*(physical u.n*rate a u.n) by ac_rfl]
    omega
  apply Nat.le_trans (Nat.pow_le_pow_left e _)
  rw [Nat.mul_pow 55]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (ratePower (Nat.lt_of_lt_of_le legal.1 legal.2.1) a))
  rw [←Nat.mul_assoc,←Nat.mul_pow,←Nat.mul_assoc 55,show (55:Nat)*2=110 by decide]
  exact Nat.le_refl _

include K in
theorem Metadata.phase (ph : Phase c ls) (on : Enabled tab sc u c.x)
    (s : Machine b f) (rep : (L.packed u).view u.n c.x s) :
    ∃ t p, ((t=s ∧ p=0) ∨ Run C (env C u weights) prog s (.step t) p) ∧
      Enabled tab sc u (contactAt c).x ∧ (L.packed u).view u.n (contactAt c).x t ∧
      p+L.credit a u.n (contactAt c).x t≤
        L.credit a u.n c.x s+allowance*slots ls+extras u ls*tax+full a u ls ∧
      (full a u ls)^(2*k)≤(110*coeff a)^(2*k)*u.n^(5*k+1) := by
  obtain ⟨_,_,_,_,tr,ch⟩ := ph.trace
  obtain ⟨t,p,path,last,hp,fee⟩ := K.chain ch on tr c.busy ph.ready s rep
  have avail:=clockCovered (a:=a) (tax:=tax) c.ok tr
  refine ⟨t,p,path,last,hp,?_,fullPower on.legal ph a⟩
  simp only [full,extras,clockBoundary,clockPrice,Nat.zero_add,Nat.mul_add,Nat.add_mul] at avail fee ⊢
  rw [Nat.mul_right_comm _ tax (slots ls)] at fee
  omega

#print axioms Metadata.phase
end WordRAM.FieldCPU
