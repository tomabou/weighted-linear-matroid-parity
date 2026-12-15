import WordClockHook
import WordFieldDriver
/-! Unified native hook for edits with argument production and clock
queries.  Allocation is tracked by an existential ledger witness: when
the outer proof switches witnesses, determinism of Ready.step transfers
the room invariant without having to compare the ledgers. -/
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


variable {L : Layout F P b f} {tax : Nat}




def Layout.packed (L : Layout F P b f) (u : Input F P) : Layout F P b f :=
  {L with mark := fun x s name top S => L.mark x s name top S ∧ ∃ D, Tracked u x D ∧ WordOrbit.Address.Room u D top}

theorem Seen.pack (old : Seen L u.n x s name top S) (tr : Tracked u x D) (cash : WordOrbit.Address.Room u D top) :
    Seen (L.packed u) u.n x s name top S :=
  ⟨⟨old.keys,D,tr,cash⟩,old.model,old.count,old.short⟩

theorem Seen.unpack (old : Seen (L.packed u) u.n x s name top S) :
    Seen L u.n x s name top S := ⟨old.keys.1,old.model,old.count,old.short⟩

theorem Seen.fit (old : Seen (L.packed u) u.n x s name top S)
    (legal : u.Legal) (busy : 0 < x.debt u) (sel : v.step=some y) :
    top+(fresh x y).length≤physical u.n ∧
    ∃ E, Tracked u y E ∧ WordOrbit.Address.Room u E (top+(fresh x y).length) := by
  obtain ⟨D,tr,room⟩:=old.keys.2
  rcases WordOrbit.one v tr busy with ⟨stop,_⟩ | ⟨y',E,g,step,paid⟩
  · rw [sel] at stop;contradiction
  obtain rfl:=Option.some.inj (step.symm.trans sel)
  have post:=room.next paid
  have :=post.bound paid.next
  have :=(WordAudit.sizes legal).2.1
  exact ⟨by omega,E,paid.next,post⟩

def Staged (a : Recipe .rect (2*k) (4*k+1)) (C : Codec F f) (weights : Ix b→Word b)
    (prog : List Code) (u : Input F P) (allowance tax : Nat) (L : Layout F P b f)
    (x y : Sheet F P) (g : Bill) (inv : Invoice F P) (s : Machine b f)
    (name : Nat→Nat) (top : Nat) (S : FiveStore.Store F) :=
  ∃ es T j reads host,
    WordField.Counted (width u.n) S T es (4*eventSlots inv) (2*x.line.width) ∧
    FiveStoreBudget.run (width u.n) S es=some (T,j) ∧
    reads≤48*physical u.n*eventSlots inv+(WordClockMin.misses x g).length ∧
    WordField.Gate.Batch P (physical u.n) (width u.n) S es T ∧
    Driver a C u weights prog (fun t=>
      Seen L u.n y t (advance x y name top) (top+(fresh x y).length) T ∧
      host+L.host y t≤L.host x s+allowance*eventSlots inv+(WordClockMin.misses x g).length*tax) S es j s reads host

theorem Staged.run (yes : Staged a C weights prog u allowance tax L x y g inv s name top S)
    (view : Seen (L.packed u) u.n x s name top S)
    (fit : ∃ E, Tracked u y E ∧ WordOrbit.Address.Room u E (top+(fresh x y).length)) (legal : u.Legal) (tr : Tracked u x D)
    (v : Ready sc u x) (paid : Debit v D y E g) :
    ∃ t p, Run C (env C u weights) prog s (.step t) p ∧ (L.packed u).view u.n y t ∧
      p+(L.credit a u.n y t+clockBank a u tax y)≤L.credit a u.n x s+clockBank a u tax x+(allowance+rate a u.n+4*prep a u.n+clockPrice a u tax)*eventSlots inv := by
  obtain ⟨es,T,j,reads,h,charged,exec,read,_,session⟩:=yes
  obtain ⟨t,p,run,⟨seen,cost⟩,lim⟩:=session.run sc
  have hm:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  have widths := (FiveStoreBudget.run_spec exec).2.1
  simp only [charged.clean,Nat.zero_mul,Nat.add_zero] at widths
  have ht : FiveBill.touches es≤physical u.n*eventSlots inv := by
    apply Nat.le_trans charged.touches
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (show 0<eventSlots inv by
      unfold eventSlots;omega))
    obtain ⟨_,act⟩:=tr
    have q := (v.state.bounded act).2
    have g := (WordAudit.sizes legal).2.1
    omega
  have budget:=amortize (a:=a) hm
    (Nat.le_trans widths (Nat.add_le_add_left charged.ranks _)) charged.ranks ht (Nat.le_refl _)
  obtain ⟨E,next,room⟩:=fit
  refine ⟨t,p,run,⟨_,_,_,seen.pack next room⟩,?_⟩
  have charge:=Nat.mul_le_mul_right (prep a u.n) charged.ranks
  rw [Nat.mul_right_comm] at charge
  have count:=view.unpack.count
  rw [Layout.credit,Layout.credit,seen.count,count,Nat.add_mul (allowance+rate a u.n+4*prep a u.n),Nat.add_mul (allowance+rate a u.n),Nat.add_mul allowance]
  have extra := clockDebit (a:=a) (tax:=tax) paid tr inv
  have over := Nat.mul_le_mul_right (inspect a u.n) read
  rw [Nat.add_mul] at over
  unfold bank receipt at budget
  unfold receipt at lim
  unfold inspect at over extra
  omega

structure Metadata (tab : TensorBlocks.Table) (a : Recipe .rect (2*k) (4*k+1))
    (C : Codec F f) (weights : Ix b→Word b) (prog : List Code)
    (sc : Scalars P) (u : Input F P) (allowance tax : Nat) (L : Layout F P b f) : Prop where
  prepare : ∀ {x : Sheet F P} {v : Ready sc u x} {D : PortLedger.Record}
      {y : Sheet F P} {E : PortLedger.Record} {g : Bill}
      {r : WordAudit.Tick F P} {m : Slip} {δ : Lex P},
      Enabled tab sc u x → Tracked u x D → 0 < x.debt u → Safe sc u x →
      v.step = some y → Debit v D y E g →
      WordAudit.Issued u x g D E r → Actual sc u x y g m →
      reward D + 2*m.hide.length ≤ reward E → Flux x y g δ →
      ∀ {s name top S}, Seen L u.n x s name top S →
      WordField.LocalPlan x y name top S ⟨m,r,δ⟩ (width u.n) (physical u.n) →
      Staged a C weights prog u allowance tax L x y g ⟨m,r,δ⟩ s name top S

variable (K : Metadata tab a C weights prog sc u allowance tax L)

include K in
theorem Metadata.tick (on : Enabled tab sc u x) (tr : Tracked u x D)
    (busy : 0 < x.debt u) (safe : Safe sc u x) (sel : v.step=some y)
    (paid : Debit v D y E g) (issue : WordAudit.Issued u x g D E r)
    (act : Actual sc u x y g m) (rew : reward D+2*m.hide.length ≤ reward E)
    (flux : Flux x y g δ) (s : Machine b f) (rep : (L.packed u).view u.n x s) :
    ∃ t p, Run C (env C u weights) prog s (.step t) p ∧ (L.packed u).view u.n y t ∧
      p+(L.credit a u.n y t+clockBank a u tax y)≤L.credit a u.n x s+clockBank a u tax x+(allowance+rate a u.n+4*prep a u.n+clockPrice a u tax)*eventSlots (⟨m,r,δ⟩ : Invoice F P) := by
  obtain ⟨name,top,S,seen⟩:=rep
  obtain ⟨low,fit⟩:=seen.fit on.legal busy sel
  have localPlan := WordField.plan paid issue act seen.model (width u.n) δ low
  exact (K.prepare on tr busy safe sel paid issue act rew flux seen.unpack localPlan).run seen fit on.legal tr v paid


def Metadata.restricted (K : Metadata tab a C weights prog sc u allowance tax L)
    (B : Boundary tab a C weights prog sc u renew (L.packed u)) :
    Restricted tab C (env C u weights) prog sc u
      (allowance+rate a u.n+4*prep a u.n+clockPrice a u tax) (renew+clockBoundary a u tax) where
  atSheet := (L.packed u).view u.n
  bank x s := L.credit a u.n x s + clockBank a u tax x
  tick := K.tick
  restart := by
    intro c ls on ph busy s rep
    obtain ⟨t,p,run,mark,cost⟩ := B.restart c on ph busy s rep
    have h : clockBank a u tax (after c) ≤ clockBoundary a u tax := by
      obtain ⟨_,tr⟩ := (WordRelative.Source.next c busy).metric
      exact clockCovered (WordRelative.Source.next c busy).ok tr
    change p+L.credit a u.n (after c) t≤L.credit a u.n (contactAt c).x s+renew at cost
    exact ⟨t,p,run,mark,by omega⟩
  harvest := by
    intro c ls on ph busy s rep
    obtain ⟨o,p,run,ans,cost⟩ := B.harvest c on ph busy s rep
    change p≤L.credit a u.n (contactAt c).x s+renew at cost
    exact ⟨o,p,run,ans,by omega⟩

#print axioms Metadata.tick
#print axioms Metadata.restricted
end WordRAM.FieldCPU

