import WordPriceJournal
namespace WordSize
open Lean.Grind ParityCode ParityPrice ParityGuard ParityProgressWitness ParityShieldPort
  PortChart.Exit ForestLine.Executable
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [DecidableEq F] [Field F]
  {sc : Scalars P} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {w : Books P} {mark : Nat → Option Nat}
  {i j k d t B S M A H n : Nat} {δ : Lex P} {π : Axis (Lex P)}

variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {z : Frontline F P} {v : Books P} {c : Cutout}

open ParityBud BoardWalk RoundState RoundState.Rotor Reopen
open PortController (span grand)
variable {x y e : Sheet F P} {D E : PortLedger.Record} {bill : Bill}
  {go : Rotor.Ready sc u x} {bs : List Bill} {T : Nat}

open ParityDefect (single)
variable {L : List Nat} {h : Harvest F P} {g : Nat × Nat}
open ParityPriceDigits (count)


open Chronicle WordOrbit WordRelative.Source
variable {W : Nat} {table : TensorBlocks.Table}
  {ls : List (WordOrbit.Invoice F P)} {ts : List (WordAudit.Tick F P)} {c₀ : Rotor.Cursor sc u}
  {tx : List (List (WordOrbit.Invoice F P))} {ans : Option (ParityLayout.Pairs Nat)}

def Audited (table : TensorBlocks.Table) (sc : Scalars P) (u : Input F P)
    (r : WordOrbit.Invoice F P) :=
  Reach table sc u r.tick.base ∧
    ∀ k δ, r.tick.key=some (k,δ) → r.tick.base.pre.cap=some (δ+δ)

theorem auditedChain (p : WordOrbit.Chain go D y E bs ts ls) (pre : Reach table sc u x) :
    ∀ r∈ls, Audited table sc u r := by
  induction p with
  | stop => simp
  | cons step _ issued _ _ _ _ ih =>
    intro r m
    rcases List.mem_cons.mp m with rfl|mem
    · refine ⟨?_,?_⟩
      · simp only [issued.whereAt];exact pre
      rcases issued.origin with ⟨off,_⟩|⟨k,δ,on,_,_,cap,_⟩
      · simp [off,WordAudit.bare]
      · simp [on,WordAudit.due]
        exact cap
    · exact ih (pre.move step) _ mem

theorem auditedPhase (p : Phase c₀ ls) (pre : Reach table sc u c₀.x) :
    ∀ r∈ls, Audited table sc u r :=
  let ⟨_,_,_,_,_,tr⟩ := p.trace; auditedChain tr pre

theorem auditedJournal (j : Journal c₀ tx ans) (pre : Reach table sc u c₀.x) :
    ∀ l∈tx,∀ r∈l, Audited table sc u r := by
  induction j with
  | endAt p _ => simpa only [List.mem_singleton,forall_eq] using auditedPhase p pre
  | moreAt p busy _ ih =>
    intro l m
    rcases List.mem_cons.mp m with rfl|m
    · exact auditedPhase p pre
    · exact ih ((pre.each _).renew busy) _ m

structure SafeInvoice (sc : Scalars P) (u : Input F P) (W : Nat) (r : WordOrbit.Invoice F P) : Prop where
  atBase : ClockSafe (mainAxis sc) (maxPrice u W) r.tick.base.line r.tick.base.book
  due : ∀ k δ, r.tick.key=some (k,δ) → (mainAxis sc).Small (maxPrice u W) δ
  elapsed : (mainAxis sc).Small (2*maxPrice u W) r.amount
  exact : ExactAmount sc u r

theorem issuedWords (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (input : Axis.Integers sc u W)
    {r : WordOrbit.Invoice F P} (pre : Audited table sc u r) (real : ExactAmount sc u r) :
    SafeInvoice sc u W r := by
  have base := guarded big even legal input pre.1
  refine ⟨base,?_,?_,real⟩
  · intro k δ key
    have ok := pre.2 k δ key
    obtain ⟨j,g,eq⟩ := Option.map_eq_some_iff.mp ok
    have p := Axis.Whole.twice (base.values.face j (Books.won g).1)
    change r.tick.base.book.q j+r.tick.base.book.q j=δ+δ at eq
    rw [eq] at p
    exact p.exact
  · obtain ⟨a,y,step,e⟩ := real
    rw [e]
    have later := guarded big even legal input (pre.1.move step)
    exact (base.origin.sub later.origin).mono (by omega)

theorem sameJournal (big : 4≤u.m) (even : u.m%2=0) (legal : u.Legal)
    (input : Axis.Integers sc u W) (j : Journal c₀ tx ans) (pre : Reach table sc u c₀.x) :
    ∃ tx', Journal c₀ tx' ans ∧ tx'.map tape=tx.map tape ∧
      ∀ l∈tx', ∀ r∈l, SafeInvoice sc u W r := by
  obtain ⟨next,j',eq,all⟩ := canonJournal j
  exact ⟨next,j',eq,fun l m r e => issuedWords big even legal input
    (auditedJournal j' pre l m r e) (all l m r e)⟩

#print axioms sameJournal
end WordSize
