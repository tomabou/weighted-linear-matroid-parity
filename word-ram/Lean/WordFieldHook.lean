import WordFieldPrice
import WordFieldBank
import WordFieldSession
import WordCPURestricted
import WordAuditScan
/-! Remaining host obligations at a sheet: dispatch and place operands,
preserve layout through the callbacks, and pay host costs. The host does
not supply a run or a cost bound for any stencil inside a Session. -/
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

structure Layout (F P : Type) (b f : Nat) where
  mark : Sheet F P → Machine b f → (Nat→Nat) → Nat → FiveStore.Store F → Prop
  pending : Sheet F P → Machine b f → Nat
  host : Sheet F P → Machine b f → Nat

variable {L : Layout F P b f}

def Layout.credit (L : Layout F P b f) (a : Recipe .rect (2*k) (4*k+1)) (n : Nat)
    (x : Sheet F P) (s : Machine b f) :=
  L.host x s + L.pending x s*reserve a n

structure Seen (L : Layout F P b f) (n : Nat) (x : Sheet F P) (s : Machine b f)
    (name : Nat→Nat) (top : Nat) (S : FiveStore.Store F) : Prop where
  keys : L.mark x s name top S
  model : WordField.Model x.line name top S
  count : L.pending x s=FiveStore.width S
  short : FiveStore.width S<width n

def Layout.view (L : Layout F P b f) (n : Nat) (x : Sheet F P) (s : Machine b f) :=
  ∃ name top S,Seen L n x s name top S

def Prepared (a : Recipe .rect (2*k) (4*k+1)) (C : Codec F f) (weights : Ix b→Word b)
    (prog : List Code) (u : Input F P) (allowance : Nat) (L : Layout F P b f)
    (x y : Sheet F P) (inv : Invoice F P) (s : Machine b f)
    (name : Nat→Nat) (top : Nat) (S : FiveStore.Store F) :=
  ∃ es T j reads host,
    WordField.Counted (width u.n) S T es (4*eventSlots inv) (2*x.line.width) ∧
    FiveStoreBudget.run (width u.n) S es=some (T,j) ∧
    reads≤48*physical u.n*eventSlots inv ∧
    Session a C u weights prog (fun t=>
      Seen L u.n y t (advance x y name top) (top+(fresh x y).length) T ∧
      host+L.host y t≤L.host x s+allowance*eventSlots inv) S es j s reads host

theorem Prepared.run (yes : Prepared a C weights prog u allowance L x y inv s name top S)
    (view : Seen L u.n x s name top S) (legal : u.Legal) (tr : Tracked u x D)
    (v : Ready sc u x) :
    ∃ t p, Run C (env C u weights) prog s (.step t) p ∧ L.view u.n y t ∧
      p+L.credit a u.n y t≤L.credit a u.n x s+(allowance+rate a u.n)*eventSlots inv := by
  obtain ⟨es,T,j,reads,h,paid,exec,read,session⟩:=yes
  obtain ⟨t,p,run,⟨seen,cost⟩,lim⟩:=session.run sc
  have hm:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  have widths := (FiveStoreBudget.run_spec exec).2.1
  simp only [paid.clean,Nat.zero_mul,Nat.add_zero] at widths
  have ht : FiveBill.touches es≤physical u.n*eventSlots inv := by
    apply Nat.le_trans paid.touches
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (show 0<eventSlots inv by
      unfold eventSlots;omega))
    obtain ⟨_,act⟩:=tr
    have q := (v.state.bounded act).2
    have g := (WordAudit.sizes legal).2.1
    omega
  have budget:=amortize (a:=a) hm
    (Nat.le_trans widths (Nat.add_le_add_left paid.ranks _)) paid.ranks ht read
  refine ⟨t,p,run,⟨_,_,_,seen⟩,?_⟩
  rw [Layout.credit,Layout.credit,seen.count,view.count,Nat.add_mul allowance]
  unfold bank at budget
  omega

structure Hook (tab : TensorBlocks.Table) (a : Recipe .rect (2*k) (4*k+1))
    (C : Codec F f) (weights : Ix b→Word b) (prog : List Code)
    (sc : Scalars P) (u : Input F P) (allowance : Nat) (L : Layout F P b f) : Prop where
  prepare : ∀ {x : Sheet F P} {v : Ready sc u x} {D : PortLedger.Record}
      {y : Sheet F P} {E : PortLedger.Record} {g : Bill}
      {r : WordAudit.Tick F P} {m : Slip} {δ : Lex P},
      Enabled tab sc u x → Tracked u x D → 0 < x.debt u → Safe sc u x →
      v.step = some y → Debit v D y E g →
      WordAudit.Issued u x g D E r → Actual sc u x y g m →
      reward D + 2*m.hide.length ≤ reward E → Flux x y g δ →
      ∀ {s name top S}, Seen L u.n x s name top S →
      WordField.Local x y name top S ⟨m,r,δ⟩ (width u.n) →
      Prepared a C weights prog u allowance L x y ⟨m,r,δ⟩ s name top S

variable (K : Hook tab a C weights prog sc u allowance L)

include K in
theorem Hook.tick (on : Enabled tab sc u x) (tr : Tracked u x D)
    (busy : 0 < x.debt u) (safe : Safe sc u x) (sel : v.step=some y)
    (paid : Debit v D y E g) (issue : WordAudit.Issued u x g D E r)
    (act : Actual sc u x y g m) (rew : reward D+2*m.hide.length ≤ reward E)
    (flux : Flux x y g δ) (s : Machine b f) (rep : L.view u.n x s) :
    ∃ t p, Run C (env C u weights) prog s (.step t) p ∧ L.view u.n y t ∧
      p+L.credit a u.n y t≤L.credit a u.n x s+(allowance+rate a u.n)*eventSlots (⟨m,r,δ⟩ : Invoice F P) := by
  obtain ⟨name,top,S,seen⟩:=rep
  have localPlan := WordField.localExec paid issue act seen.model (width u.n) δ
  exact (K.prepare on tr busy safe sel paid issue act rew flux seen localPlan).run seen on.legal tr v

#print axioms Hook.tick
end WordRAM.FieldCPU
