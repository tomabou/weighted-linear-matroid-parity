import WordFieldInvoice
import WordThreadPortal
/-! Concrete local host budget and a single physical deployment. The
Host proof obligation below is intentional: repeated data preparation,
inter-port transfers and price bookkeeping must still be implemented.
No arbitrary price for the two sweeps or the release calls remains. -/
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
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f k top allowance renew j reads host : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {weights : Ix b→ Word b} {prog : List Code}
  {S T : FiveStore.Store F} {es : List (Op F)} {name : Nat→Nat}
  {a : Recipe .rect (2*k) (4*k+1)} {tab : TensorBlocks.Table}
  {x y : Sheet F P} {D E : PortLedger.Record} {v : Ready sc u x}
  {g : Bill} {r : WordAudit.Tick F P} {m : Slip} {δ : ParityPrice.Lex P}
  {s : Machine b f} {inv : Invoice F P} {ls : List (Invoice F P)} {c : Cursor sc u}


variable {L : Layout F P b f} {tax : Nat}





open FiveIndexCost (depth)

variable {R w : Nat}


namespace Fine
open Portal (stationed station)
open Joined (Exits)
variable {front back : List Code} {out : Exits} {exit : Nat}

def Worked (a : Recipe .rect (2*k) (4*k+1)) (C : Codec F f) (weights : Ix b→Word b)
    (prog : List Code) (u : Input F P) (R w : Nat) (L : Layout F P b f)
    (x y : Sheet F P) (g : Bill) (inv : Invoice F P) (s : Machine b f)
    (name : Nat→Nat) (top : Nat) (S : FiveStore.Store F) :=
  ∃ es T j reads host,
    WordField.Counted (width u.n) S T es (4*eventSlots inv) (2*x.line.width) ∧
    FiveStoreBudget.run (width u.n) S es=some (T,j) ∧
    reads≤48*physical u.n*eventSlots inv+(WordClockMin.misses x g).length ∧
    WordField.Gate.Batch P (physical u.n) (width u.n) S es T ∧
    Driver a C u weights prog (fun t=>
      Seen L u.n y t (advance x y name top) (top+(fresh x y).length) T ∧
      host+L.host y t≤L.host x s+schedule a u x inv R w+(WordClockMin.misses x g).length*missFee u R w) S es j s reads host


structure Host (tab : TensorBlocks.Table) (a : Recipe .rect (2*k) (4*k+1))
    (C : Codec F f) (weights : Ix b→Word b) (prog : List Code)
    (sc : Scalars P) (u : Input F P) (R w : Nat) (L : Layout F P b f) : Prop where
  prepare : ∀ {x : Sheet F P} {v : Ready sc u x} {D : PortLedger.Record}
      {y : Sheet F P} {E : PortLedger.Record} {g : Bill}
      {r : WordAudit.Tick F P} {m : Slip} {δ : ParityPrice.Lex P},
      Enabled tab sc u x → Tracked u x D → 0 < x.debt u → Safe sc u x →
      v.step = some y → Debit v D y E g →
      WordAudit.Issued u x g D E r → Actual sc u x y g m →
      reward D + 2*m.hide.length ≤ reward E → Flux x y g δ →
      ∀ {s name top S}, Seen L u.n x s name top S →
      WordField.LocalPlan x y name top S ⟨m,r,δ⟩ (width u.n) (physical u.n) →
      Worked a C weights prog u R w L x y g ⟨m,r,δ⟩ s name top S


theorem Host.bridge (H : Host tab a C weights prog sc u R w L) :
    Metadata tab a C weights prog sc u (quote a u R w) (missFee u R w) L := by
  constructor
  intro x v D y E g r m δ on tr busy safe sel paid issue act rew flux s name top S seen localPlan
  obtain ⟨es,T,j,reads,h,counted,run,queries,batch,driver⟩:=
    H.prepare on tr busy safe sel paid issue act rew flux seen localPlan
  refine ⟨es,T,j,reads,h,counted,run,queries,batch,driver.weaken ?_⟩
  intro t he
  obtain ⟨seen',lim⟩:=he
  exact ⟨seen',Nat.le_trans lim (Nat.add_le_add_right
    (Nat.add_le_add_left (debit on.legal tr v a ⟨m,r,δ⟩ R w) _) _)⟩

def ordinary (u : Input F P) (R w : Nat) :=
  6*grand u*(depth (6*grand u)*Exact.charge R w+36)+16+
    (186*grand u+12+384*WordAudit.lane (grand u) R w)+128*grand u*missFee u R w

def allField (a : Recipe .rect (2*k) (4*k+1)) (u : Input F P) (ls : List (Invoice F P)) :=
  full a u ls+6*grand u*Consult.bump a u*Native.slots ls

theorem power (legal : u.Legal) (ph : Phase c ls) (a : Recipe .rect (2*k) (4*k+1)) :
    (allField a u ls)^(2*k)≤(116*coeff a)^(2*k)*u.n^(5*k+1) := by
  have sz:=(WordAudit.sizes legal).2.1
  have ln : Native.slots ls≤3*physical u.n := by
    have h:=ph.bound
    unfold Native.slots; omega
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
  have lift : 6*grand u*Consult.bump a u≤rate a u.n := by
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    exact Nat.mul_le_mul (by omega) (show Consult.bump a u≤inspect a u.n from Nat.le_succ _)
  have e : allField a u ls≤58*(physical u.n*rate a u.n) := by
    have w : rate a u.n+4*prep a u.n+clockPrice a u 0≤18*rate a u.n := by omega
    apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add h (Nat.mul_le_mul w ln)) (Nat.mul_le_mul lift ln))
    rw [show rate a u.n*(3*physical u.n)=3*(physical u.n*rate a u.n) by ac_rfl]
    rw [show 18*rate a u.n*(3*physical u.n)=18*3*(physical u.n*rate a u.n) by ac_rfl]
    omega
  apply Nat.le_trans (Nat.pow_le_pow_left e _)
  rw [Nat.mul_pow 58]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (ratePower (Nat.lt_of_lt_of_le legal.1 legal.2.1) a))
  rw [←Nat.mul_assoc,←Nat.mul_pow,←Nat.mul_assoc 58,show (58:Nat)*2=116 by decide]


theorem Host.phase (H : Host tab a C weights prog sc u R w L)
    (ph : Phase c ls) (on : Enabled tab sc u c.x)
    (s : Machine b f) (rep : (L.packed u).view u.n c.x s) :
    ∃ t p, ((t=s ∧ p=0) ∨ Run C (env C u weights) prog s (.step t) p) ∧
      Enabled tab sc u (contactAt c).x ∧ (L.packed u).view u.n (contactAt c).x t ∧
      p+L.credit a u.n (contactAt c).x t≤
        L.credit a u.n c.x s+ordinary u R w*Native.slots ls+extras u ls*missFee u R w+allField a u ls ∧
      (allField a u ls)^(2*k)≤(116*coeff a)^(2*k)*u.n^(5*k+1) := by
  obtain ⟨t,p,path,last,hp,fee,_⟩:=H.bridge.phase ph on s rep
  refine ⟨t,p,path,last,hp,?_,power on.legal ph a⟩
  have eq : quote a u R w=ordinary u R w+6*grand u*Consult.bump a u := by
    unfold quote ordinary Consult.rate
    rw [Nat.mul_add (6*grand u)]
    omega
  rw [eq,Nat.add_mul] at fee
  unfold allField;omega

def bind (H : Host tab a C weights (stationed a front out exit back) sc u R w L)
    (B : Boundary tab a C weights (stationed a front out exit back) sc u renew (L.packed u)) :
    Restricted tab C (env C u weights) (stationed a front out exit back) sc u
      (quote a u R w+rate a u.n+4*prep a u.n+clockPrice a u (missFee u R w))
      (renew+clockBoundary a u (missFee u R w)) := H.bridge.restricted B

#print axioms bind
#print axioms Host.phase
end Fine
end WordRAM.FieldCPU
