import ForestChronicle

/-!
A deterministic repeated search on the post-merge matrix. Each round
either uses a currently tight contact, or first advances the price to
the least deadline. A nonterminal round removes exactly one idle line.
The log records the actual endpoints and any positive motion taken.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityBud ParityGuard
variable {F P : Type} {u : Input F P}

namespace Executable

structure Tick (P : Type) where
  delay : Option (Lex P)
  i : Nat
  j : Nat

structure Capture (P : Type) where
  state : Pulse P
  i : Nat
  j : Nat
  log : List (Tick P)

def prepend (e : Tick P) (b : Capture P) := {b with log := e::b.log}

variable [IntModule P] [LE P] [DecidableLE P] [Field F] [DecidableEq F] [DecidableEq P]
  (u : Input F P) (sc : Scalars P) (t : ParityInit.Table Nat F) (z : Result P) (c : Choice)

def attempt (s : Pulse P) : Option (Pulse P × Tick P) :=
  match probe u t z c s with
  | some (i,j) => some (s,⟨none,i,j⟩)
  | none =>
    (moveNext u sc t z c s).bind (fun a =>
      (probe u t z c a).map (fun e => (a,⟨some (a.time - s.time),e.1,e.2⟩)))

def drive : Nat → Pulse P → Option (Capture P)
  | 0, _ => none
  | n+1, s =>
    (attempt u sc t z c s).bind (fun p =>
      let a := p.1
      let e := p.2
      if e.j ∈ a.R then some ⟨a,e.i,e.j,[e]⟩
      else (drive n (attach a e.j)).map (prepend e))

def second : Option (Capture P) :=
  let c' := select u z
  let s := Executable.start u t z c'
  drive u sc t z c' (s.L.length+1) s
end Executable

namespace Post
open ForestLine.Executable
variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {s a : Pulse P}
  {c : Choice} {e : Tick P} {b : Capture P}

inductive Trial (q : Post w) (s : Pulse P) : Option (Lex P) → Pulse P → Prop where
  | now : Trial q s none s
  | rise {δ} (d : q.Dial s δ) : Trial q s (some δ) (q.increase s δ)

inductive Trail (q : Post w) : Pulse P → Capture P → Prop where
  | finish {s a : Pulse P} (e : Tick P) (trial : q.Trial s e.delay a)
      (hit : q.Hit a e.i e.j) (live : e.j ∈ a.R) :
      Trail q s ⟨a,e.i,e.j,[e]⟩
  | more {s a : Pulse P} (e : Tick P) (trial : q.Trial s e.delay a)
      (hit : q.Hit a e.i e.j) (idle : e.j/2 ∈ a.L) {b : Capture P}
      (tail : Trail q (Executable.attach a e.j) b) : Trail q s (prepend e b)

theorem Trial.continueFrom (tr : q.Trial s e.delay a) (prev : q.Chronicle c s) :
    q.Chronicle c a := by
  generalize h : e.delay = d at tr
  cases tr with
  | now => exact prev
  | rise d => exact .dial prev d

theorem Trial.sizes {d : Option (Lex P)} (tr : q.Trial s d a) :
    a.R = s.R ∧ a.L = s.L := by
  cases tr <;> exact ⟨rfl,rfl⟩

theorem attempt (v : ParityPriceEvent.Valid u sc t) (h : Readout c q)
    (even : u.m%2 = 0) (pos : 0 < ParityDefect.defect t.B (ParityCollision.lines u))
    (m : q.Market s) :
    ∃ a e, Executable.attempt u sc t z c s = some (a,e) ∧
      q.Trial s e.delay a ∧ q.Hit a e.i e.j := by
  rw [Executable.attempt]
  cases p : probe u t z c s with
  | some pair =>
    obtain ⟨x,y⟩ := pair
    exact ⟨s,⟨none,x,y⟩,rfl,.now,m.found v h p⟩
  | none =>
    obtain ⟨δ,next,d⟩ := m.scan v h ((quiet v h).mp p) even pos
    dsimp only
    rw [next,Option.bind_some]
    cases e : probe u t z c (q.increase s δ) with
    | none => exact (d.opened ((quiet v h).mp e)).elim
    | some pair =>
      obtain ⟨x,y⟩ := pair
      refine ⟨_,⟨some δ,x,y⟩,?_,.rise d,d.market.found v h e⟩
      rw [Option.map_some]
      have eq : (q.increase s δ).time - s.time = δ := by
        change s.time + δ - s.time = δ
        grind
      rw [eq]

theorem total (v : ParityPriceEvent.Valid u sc t) (h : Readout c q)
    (even : u.m%2 = 0) (pos : 0 < ParityDefect.defect t.B (ParityCollision.lines u))
    (n : Nat) (ch : q.Chronicle c s) (fuel : s.L.length < n) :
    ∃ b, Executable.drive u sc t z c n s = some b ∧ q.Trail s b := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    obtain ⟨a,e,p,tr,hit⟩ := attempt v h even pos ch.market
    rw [Executable.drive,p,Option.bind_some]
    dsimp only
    by_cases live : e.j ∈ a.R
    · rw [ite_eq_left live]
      exact ⟨_,rfl,.finish e tr hit live⟩
    have idle := hit.target.resolve_left live
    have next := Chronicle.attach (tr.continueFrom ch) hit idle
    have room : (Executable.attach a e.j).L.length < n := by
      change (a.L.erase (e.j/2)).length < n
      have full := List.length_pos_of_mem idle
      rw [List.length_erase_of_mem idle]
      have eq := tr.sizes.2
      rw [eq] at full ⊢
      omega
    obtain ⟨b,result,tail⟩ := ih next room
    rw [ite_eq_right live,result,Option.map_some]
    exact ⟨_,rfl,.more e tr hit idle tail⟩
#print axioms Trial.continueFrom
#print axioms Trial.sizes
#print axioms attempt
#print axioms total

end Post
end ForestLine
