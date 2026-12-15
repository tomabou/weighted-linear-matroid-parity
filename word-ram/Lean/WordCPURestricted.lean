import WordCPUSource
import WordSourceWindow
namespace WordRAM.Native
open Lean.Grind Ordinary ParityCode ParityPrice ForestLine.Executable
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative WordRelative.Source
open PortController (grand)

set_option maxHeartbeats 1200000
set_option maxRecDepth 4500

variable {F P : Type} {b f : Nat}


variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {C : Codec F f} {I : InputROM b f}
  {prog : List Code} {rate renew : Nat} {x y z : Sheet F P}
  {D E : PortLedger.Record} {a : Ready sc u x}
  {bs : List Bill} {ts : List (WordAudit.Tick F P)} {ls : List (Invoice F P)}
  {c : Cursor sc u} {j : List (List (Invoice F P))} {ans : Answer}


variable {T : TensorBlocks.Table} {start : Nat}

/-- Only supplied at actual search sheets; includes every driver premise
needed to specialize the bounded primary-coordinate theorem. -/
structure Enabled (T : TensorBlocks.Table) (sc : Scalars P) (u : Input F P)
    (x : Sheet F P) : Prop where
  big : 4 ≤ u.m
  even : u.m%2=0
  legal : u.Legal
  good : Good T sc u (boot T sc u)
  reached : Reach T sc u x

theorem Enabled.move (h : Enabled T sc u x) (step : a.step = some y) :
    Enabled T sc u y :=
  ⟨h.big,h.even,h.legal,h.good,h.reached.move step⟩

theorem Enabled.reenter (h : Enabled T sc u (contactAt c).x)
    (busy : 0 < (after c).debt u) : Enabled T sc u (after c) :=
  ⟨h.big,h.even,h.legal,h.good,h.reached.renew busy⟩

/-- Unlike Link, no local machine branch is required to work with
arbitrary Ready seeds: the reachability proof is carried as an invariant,
not as additional input to the CPU. -/
structure Restricted (T : TensorBlocks.Table) (C : Codec F f) (I : InputROM b f) (prog : List Code)
    (sc : Scalars P) (u : Input F P) (rate renew : Nat) where
  atSheet : Sheet F P → Machine b f → Prop
  bank : Sheet F P → Machine b f → Nat
  tick : ∀ {x : Sheet F P} {a : Ready sc u x} {D : PortLedger.Record}
      {y : Sheet F P} {E : PortLedger.Record} {g : Bill}
      {r : WordAudit.Tick F P} {m : Slip} {δ : Lex P},
      Enabled T sc u x → Tracked u x D → 0 < x.debt u → Safe sc u x →
      a.step = some y → Debit a D y E g →
      WordAudit.Issued u x g D E r → Actual sc u x y g m →
      reward D + 2*m.hide.length ≤ reward E → Flux x y g δ →
      ∀ s, atSheet x s → ∃ t p, Run C I prog s (.step t) p ∧ atSheet y t ∧
        p + bank y t ≤ bank x s + rate * eventSlots (⟨m,r,δ⟩ : Invoice F P)
  restart : ∀ (c : Cursor sc u) {ls : List (Invoice F P)},
      Enabled T sc u (contactAt c).x → Phase c ls → 0 < (after c).debt u → ∀ s, atSheet (contactAt c).x s →
      ∃ t p, Run C I prog s (.step t) p ∧ atSheet (after c) t ∧
        p + bank (after c) t ≤ bank (contactAt c).x s + renew
  harvest : ∀ (c : Cursor sc u) {ls : List (Invoice F P)},
      Enabled T sc u (contactAt c).x → Phase c ls → (after c).debt u = 0 → ∀ s, atSheet (contactAt c).x s →
      ∃ o p, Run C I prog s (.finish o) p ∧
        reveal o = (contactAt c).x.harvest.result sc u ∧
        p ≤ bank (contactAt c).x s + renew

variable (L : Restricted T C I prog sc u rate renew)

def Restricted.link : Link C I prog sc u rate renew where
  atSheet x s := Enabled T sc u x ∧ L.atSheet x s
  bank := L.bank
  tick := by
    intro x a D y E g r m δ tr busy safe eq paid issue act rew flux s rep
    obtain ⟨t,p,run,view,fee⟩ :=
      L.tick rep.1 tr busy safe eq paid issue act rew flux s rep.2
    exact ⟨t,p,run,⟨rep.1.move eq,view⟩,fee⟩
  restart := by
    intro c ls ph busy s rep
    obtain ⟨t,p,run,view,fee⟩ := L.restart c rep.1 ph busy s rep.2
    exact ⟨t,p,run,⟨rep.1.reenter busy,view⟩,fee⟩
  harvest := by
    intro c ls ph done s rep
    exact L.harvest c rep.1 ph done s rep.2

structure Loading (start : Nat) : Prop where
  empty : u.m = 0 → ∃ p, Run C I prog (cold C I) (.finish (some [])) p ∧ p ≤ start
  odd : u.m%2 = 1 → ∃ p, Run C I prog (cold C I) (.finish none) p ∧ p ≤ start
  pair : u.m = 2 → ∃ o p, Run C I prog (cold C I) (.finish o) p ∧ reveal o = two sc u ∧ p ≤ start
  large : 4 ≤ u.m → u.m%2 = 0 → ∀ ok : Good T sc u (boot T sc u),
    ∃ s p, Run C I prog (cold C I) (.step s) p ∧ L.atSheet (seed ok).x s ∧
      p + L.bank (seed ok).x s ≤ start


theorem Restricted.entry (full : Full u) (p : Loading L start) : Entry L.link T start := by
  refine ⟨p.empty,p.odd,p.pair,?_⟩
  intro big even ok
  obtain ⟨s,j,run,rep,fee⟩ := p.large big even ok
  have h : Enabled T sc u (seed ok).x :=
    ⟨big,even,Source.legal full (by omega),ok,Reach.start ok⟩
  exact ⟨s,j,run,⟨h,rep⟩,fee⟩

theorem Restricted.all (full : Full u) (p : Loading L start) :
    ∃ o j, Run C I prog (cold C I) (.finish o) j ∧ reveal o = Source.dispatch T sc u full ∧
      u.right (reveal o) ∧ j ≤ start + (u.m/2-1)*(rate*(76*grand u)+renew) :=
  L.link.all full (L.entry full p)

#print axioms Restricted.link
#print axioms Restricted.all
end WordRAM.Native
