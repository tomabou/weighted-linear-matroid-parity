import PortLibraryKeep
import PortLibraryShift
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! New filings are indexed by the *retained* labels. Existing ones,
including nested ones in the two absorbed arms, remain unchanged.
The proof of the extension is factored through its actual branch words
so that even a hot recut may reuse the hidden-volume step. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
open Sweeper (Weather Witness Clear Pass Repair)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800
variable {F P : Type} {u : Input F P} {a : Desk F P} {s z : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat} {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}
open ParityBR ParityBRUnique ParitySenderCuts
open SinglePortStart PortController ParityDefect
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  [LT P] [Std.LawfulOrderLT P] {δ : Lex P}

variable {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
set_option linter.unusedSectionVars false


open Reopen.Gauge.Stack (extend birth retained bornLabel)

def addVolumes (w : Books P) (storage : Nat→Nat→List Nat) (rows : Nat→List Nat)
    (k : Nat) := if k=Desk.spare w.cs then rows else storage k

theorem Library.bind (p : Library u s w routes storage)
    (net : Network u s.desk s.mark w)
    (plan : s.desk.s.Plan c t b) (st : s.desk.s.before c=some r)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b))
    (seen : ∀i, s.desk.s.keep c i → i∈s.desk.shelf.axes)
    (file : ∀i,s.desk.s.keep c i →
      Ward u (s.desk.clip c t b) (w.folder s.desk c t b) i b (xs i) ∧
      Occupies u (w.folder s.desk c t b) (b::xs i) ∧
      ∀j∈xs i,area s.desk c t j=true) :
    Library u (bindWord s c t b) (w.folder s.desk c t b)
      (extend s.desk w c routes) (addVolumes w storage xs) := by
  obtain ⟨ks,mask,_,stem⟩ := w.pushNew st fr
  constructor
  · intro n mn i mi
    rw [ks] at mn
    rcases List.mem_cons.mp mn with rfl|old
    · rw [Reopen.Gauge.Stack.extend,if_pos rfl,birth,List.mem_filter] at mi
      obtain ⟨q,a,d⟩ := file i (of_decide_eq_true mi.2)
      rw [addVolumes,if_pos rfl,mask,stem]
      exact ⟨q.volume,a,d⟩
    rw [retained old] at mi
    obtain ⟨q,a,d⟩ := p.stored n old i mi
    have oldData := w.pushOld st t b old
    rw [addVolumes,if_neg (Nat.ne_of_lt (Desk.spareGt old)),oldData.2.2,oldData.2.1]
    exact ⟨q.hidden net old d fr st,q.lifted net old d fr st a,d⟩
  intro i j on tag ne n mn e
  rw [ks] at mn
  have hidden (old : n∈w.cs) : j=w.stalk n :=
    e.trans (w.pushOld st t b old).2.2
  rcases splitPlay plan st fr on tag ne with ⟨keep,rfl⟩|⟨play,_,mb⟩
  · rcases List.mem_cons.mp mn with rfl|old
    · rw [Reopen.Gauge.Stack.extend,if_pos rfl,birth,List.mem_filter]
      exact ⟨seen i keep,decide_eq_true keep⟩
    exact False.elim (fr.2.1 ((hidden old).symm ▸ (net.stalk old).1))
  rcases List.mem_cons.mp mn with rfl|old
  · have blocked : j=b := e.trans stem
    exact False.elim (fr.2.1 (blocked ▸ (net.marks _ _ mb).1))
  rw [retained old]
  exact p.member i j play mb ne n old (hidden old)

theorem Library.folded (p : Library u s w routes storage) (h : Station sc u s w)
    (top : Topology w) (period : Season s w)
    (hit : s.desk.meet=some (x,y)) (fork : Fork h.armed.ready.live.family x y c)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) :
    Library u (bindWord s c t b) (w.folder s.desk c t b)
      (extend s.desk w c routes)
      (addVolumes w storage (signedInscribe s.desk s.mark c t (indexWords s w storage))) := by
  have v := h.armed.ready.live
  have q := p.read h.escrow.toNetwork h.ports
  obtain ⟨r,st⟩ := h.plain.normal v fork (v.found hit).2.2
  have plan := v.book.plan (b:=v.family) rfl rfl fork (v.free fr)
  apply p.bind h.escrow.toNetwork plan st fr (fun _ m=>v.bound _ m.1)
  intro i keep
  rw [signedInscribe,if_pos (show s.desk.s.g.block i∈c.keys s.desk.s.g.block from keep.2.1)]
  obtain ⟨roll,l⟩ := q.words.weave h top period hit fork st keep
  have inside := fun j m=>show area s.desk c t j=true from
    decide_eq_true (.inr ⟨l.axis m,l.mask j m⟩)
  refine ⟨l.inside h.escrow h.armed.ready.table v (units:=v.family) rfl fork st fr,
    (q.load h keep.1 roll).inner h.escrow.toNetwork st fr l.target inside,?_⟩
  intro j mj
  rcases List.mem_cons.mp mj with rfl|old
  · exact atTip ..
  exact inside _ old

#print axioms Library.bind
#print axioms Library.folded
end PortChart.Exit
