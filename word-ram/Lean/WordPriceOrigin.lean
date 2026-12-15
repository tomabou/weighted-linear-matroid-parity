import WordPriceContact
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


def mainAxis (sc : Scalars P) := (Axis.scalar sc).primary
def now (x : Sheet F P) := x.line.desk.s.origin

theorem tickets (g : Rotor.Ready sc u x) (track : Tracked u x D) : x.book.cs.length≤2*grand u :=
  let ⟨_,p⟩ := track; p.hist.place.bound p.hist.valid.final g.state.mounted.st.escrow.unique

theorem renewal (g : Rotor.Ready sc u x) (endp : WordOrbit.Contact x) :
    x.harvest.Restart sc u x.routes := by
  obtain ⟨stop,i,j,hit⟩ := endp
  have diff : x.line.desk.ancestorAt i≠x.line.desk.ancestorAt j := by
    intro same
    simp [Frontline.next,hit,same] at stop
  rw [Sheet.harvest,hit]
  exact (g.state.cross hit diff).restart

theorem monotone (tr : Rotor.Debit go D y E bill) : now y ≤ now x := by
  cases tr.event with
  | edit step _ =>
    have eq := (WordRelative.edit go.state.mounted.st step).origin
    simp only [now,Sheet.next];rw [eq];grind only
  | @join i j t d _ _ _ fr _ =>
    have eq := (observed (w:=x.book) fr (x.line.desk.route x.line.mark (x.line.desk.indexedFork i j))).1
    exact Std.le_of_eq eq
  | rise => exact Std.le_refl _
  | @pulse δ _ trail _ p =>
    have pos := p.event.pos
    change x.pre.line.desk.s.origin-δ ≤ x.line.desk.s.origin
    rw [trail.structural.1]
    grind only
  | @release δ _ _ _ _ _ _ _ trail _ same _ evt _ old _ =>
    have q := (Reissue.release old evt same).time
    change _ = x.pre.line.desk.s.origin-δ at q
    have pos := evt.pos
    rw [trail.structural.1] at q
    exact Std.le_trans (Std.le_of_eq q) (by unfold now;grind only)

theorem earlier (p : WordOrbit.Path go D y E bs) : now y ≤ now x := by
  induction p with
  | nil => exact Std.le_refl _
  | cons tr _ ih => exact Std.le_trans ih (monotone tr)

theorem retrospective (g : Rotor.Ready sc u x) (track : Tracked u x D)
    (busy : 0<x.debt u) (src : Tether π S u x.line) (bounds : Weight π S sc u) :
    ∃ z : Lex P,z≤now x ∧ π.Small (grand u*S) z := by
  obtain ⟨y,E,bs,p,stop⟩ := WordOrbit.complete g track busy
  have r := renewal (p.path.last track).1 stop
  exact ⟨now y,earlier p.path,contact r.contact bounds (src.path p.path)⟩

theorem main_le {x y : Lex P} {i j : Int} (a : (mainAxis sc).R x i)
    (b : (mainAxis sc).R y j) (le : x≤y) : i≤j :=
  (Axis.ordered (sc:=sc) (x:=x.main) (y:=y.main) a b).mp (ParityPrice.compare x y |>.mp le).1

theorem squeeze {x y z : Lex P} (a : (mainAxis sc).Small A x)
    (b : (mainAxis sc).Small B z) (lo : x≤y) (hi : y≤z) (h : (mainAxis sc).Small H y) :
    (mainAxis sc).Small (A+B) y := by
  obtain ⟨_,f,a⟩ := a
  obtain ⟨_,g,b⟩ := b
  obtain ⟨q,e,_⟩ := h
  have x₁ := main_le f e lo
  have x₂ := main_le e g hi
  exact ⟨q,e,by omega⟩

def limit (u : Input F P) (S : Nat) := grand u*S+3*S

theorem budget (g : Rotor.Ready sc u x) (track : Tracked u x D)
    (busy : 0<x.debt u) (src : Tether (mainAxis sc) S u x.line)
    (bounds : Weight (mainAxis sc) S sc u)
    (hi : now x ≤ δ) (cap : (mainAxis sc).Small (3*S) δ)
    (lattice : (mainAxis sc).Small H (now x)) :
    (mainAxis sc).Small (limit u S) (now x) := by
  obtain ⟨_,lo,p⟩ := retrospective g track busy src bounds
  exact squeeze p cap lo hi lattice

#print axioms retrospective
#print axioms budget
end WordSize

