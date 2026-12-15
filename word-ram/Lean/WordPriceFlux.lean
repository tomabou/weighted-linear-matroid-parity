import WordPriceKeys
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


open Chronicle WordOrbit Reopen.Gauge Reopen.Gauge.Stack

/-- The loose Flux witness can always be chosen to be the actual elapsed amount. -/
theorem actualFlux (p : Debit go D y E bill) : Flux x y bill (now x-now y) := by
  have same (δ : Lex P) (S : x.pre.line.desk.s=x.line.desk.s)
      (M : x.pre.line.mark=x.line.mark) :
      shifted x.line x.book δ=x.book.tick x.pre.line.desk x.pre.line.mark δ := by
    simp only [shifted,Books.tick,velocity,S,M]
  have act (δ : Lex P) {y : Sheet F P} (ax : now y=now x-δ) : now x-now y=δ := by grind only
  have idle {y : Sheet F P} (ax : now y=now x) : now x-now y=0 := by grind only
  cases p.event with
  | edit step _ =>
    have eq := (WordRelative.edit go.state.mounted.st step).origin
    rw [idle (by simp only [now,Sheet.next];rw [eq];grind only)]
    exact ⟨fun _=>rfl,by rw [zeroTick];exact Mint.edit _ _⟩
  | @join i j t d _ _ _ fr _ =>
    have eq := (observed (w:=x.book) fr (x.line.desk.route x.line.mark (x.line.desk.indexedFork i j))).1
    rw [idle (by exact eq)]
    exact ⟨fun _=>rfl,by rw [zeroTick];exact Mint.reply _ _ _ _ _ _⟩
  | rise _ _ =>
    rw [idle (by rfl)]
    exact ⟨fun _=>rfl,by rw [zeroTick];exact Mint.stay _ _⟩
  | @pulse δ _ trail _ _ =>
    obtain ⟨e,m,_⟩ := trail.structural
    rw [act δ (by change x.pre.line.desk.s.origin-δ=x.line.desk.s.origin-δ;rw [e])]
    exact ⟨fun h=>by contradiction,by rw [same δ e m];exact Mint.stay _ _⟩
  | @release δ l q t d k E closed trail clean eq names evt cap old paid =>
    obtain ⟨e,m,_⟩ := trail.structural
    have rel := (Reissue.release old evt eq).time
    change _ = x.pre.line.desk.s.origin-δ at rel
    rw [e] at rel
    rw [act δ (by exact rel)]
    refine ⟨fun h=>by contradiction,?_⟩
    rw [same δ e m]
    apply Mint.drop old.zero
    change Mint _ _ q.result.book
    cases hot : q.result.spent with
    | false =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,cold,_⟩ := old.split.detail
      rw [(cold hot).2.1];exact Mint.stay _ _
    | true =>
      unfold Finished at paid
      rw [ite_eq_left hot] at paid
      obtain ⟨pre,r,y,xs,app,tree,st,fr,bk,_⟩ := paid
      rw [bk];exact Mint.born _ _ _ _ _ _

#print axioms actualFlux
end WordSize

