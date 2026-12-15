import WordFieldHook
/-! Full native search-period simulation, conditional only on the host
interface (layout, placement, dispatch, queries and operand preparation).
No hypothesis about initialization, restart, or final harvesting is
needed to price a search period. The adapter for the full driver keeps
those separate obligations explicit. -/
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
  (K : Hook tab a C weights prog sc u allowance L)

include K in
theorem Hook.chain (ch : Chain v D y E bs ts ls)
    (on : Enabled tab sc u x) (tr : Tracked u x D) (busy : 0 < x.debt u)
    (safe : Safe sc u x) (s : Machine b f) (rep : L.view u.n x s) :
    ∃ t p, ((t=s ∧ p=0) ∨ Run C (env C u weights) prog s (.step t) p) ∧
      Enabled tab sc u y ∧ L.view u.n y t ∧
      p+L.credit a u.n y t≤L.credit a u.n x s+(allowance+rate a u.n)*slots ls := by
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

theorem phasePower (legal : u.Legal) (ph : Phase c ls) (a : Recipe .rect (2*k) (4*k+1)) :
    (rate a u.n*slots ls)^(2*k)≤(6*coeff a)^(2*k)*u.n^(5*k+1) := by
  have ln : slots ls≤3*physical u.n := by
    have h:=ph.bound
    have sz:=(WordAudit.sizes legal).2.1
    unfold slots
    omega
  have est : rate a u.n*slots ls ≤3*(physical u.n*rate a u.n) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ ln)
    exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_trans (Nat.pow_le_pow_left est _)
  rw [Nat.mul_pow 3]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (ratePower (Nat.lt_of_lt_of_le legal.1 legal.2.1) a))
  rw [←Nat.mul_assoc,←Nat.mul_pow,←Nat.mul_assoc 3,show (3:Nat)*2=6 by decide]
  exact Nat.le_refl _

include K in
theorem Hook.phase (ph : Phase c ls) (on : Enabled tab sc u c.x)
    (s : Machine b f) (rep : L.view u.n c.x s) :
    ∃ t p, ((t=s ∧ p=0) ∨ Run C (env C u weights) prog s (.step t) p) ∧
      Enabled tab sc u (contactAt c).x ∧ L.view u.n (contactAt c).x t ∧
      p+L.credit a u.n (contactAt c).x t≤
        L.credit a u.n c.x s+allowance*slots ls+rate a u.n*slots ls ∧
      (rate a u.n*slots ls)^(2*k)≤(6*coeff a)^(2*k)*u.n^(5*k+1) := by
  obtain ⟨_,_,_,_,tr,ch⟩ := ph.trace
  obtain ⟨t,p,path,last,hp,fee⟩ := K.chain ch on tr c.busy ph.ready s rep
  rw [Nat.add_mul allowance,←Nat.add_assoc] at fee
  exact ⟨t,p,path,last,hp,fee,phasePower on.legal ph a⟩

structure Boundary (tab : TensorBlocks.Table) (a : Recipe .rect (2*k) (4*k+1))
    (C : Codec F f) (weights : Ix b→Word b) (prog : List Code)
    (sc : Scalars P) (u : Input F P) (renew : Nat) (L : Layout F P b f) : Prop where
  restart : ∀ (c : Cursor sc u) {ls : List (Invoice F P)},
      Enabled tab sc u (contactAt c).x → Phase c ls → 0 < (after c).debt u → ∀ s, L.view u.n (contactAt c).x s →
      ∃ t p, Run C (env C u weights) prog s (.step t) p ∧ L.view u.n (after c) t ∧
        p+L.credit a u.n (after c) t≤L.credit a u.n (contactAt c).x s+renew
  harvest : ∀ (c : Cursor sc u) {ls : List (Invoice F P)},
      Enabled tab sc u (contactAt c).x → Phase c ls → (after c).debt u = 0 → ∀ s, L.view u.n (contactAt c).x s →
      ∃ o p, Run C (env C u weights) prog s (.finish o) p ∧
        reveal o = (contactAt c).x.harvest.result sc u ∧
        p≤L.credit a u.n (contactAt c).x s+renew

def Hook.restricted (K : Hook tab a C weights prog sc u allowance L)
    (B : Boundary tab a C weights prog sc u renew L) :
    Restricted tab C (env C u weights) prog sc u (allowance+rate a u.n) renew where
  atSheet := L.view u.n
  bank := L.credit a u.n
  tick := K.tick
  restart := B.restart
  harvest := B.harvest

#print axioms Hook.phase
#print axioms Hook.restricted
end WordRAM.FieldCPU
