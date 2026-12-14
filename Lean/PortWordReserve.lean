import PortChartOccupied
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Signed local words. A marked interior can contribute the entire
incoming side of a negative block; it is not treated as a singleton
gate. The marked bud itself is then the sole outgoing letter. -/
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


def signedNotes (a : Desk F P) (mark : Nat→Option Nat) (xs : Nat→List Nat) : Diary where
  I i := if mark (a.s.g.block i)=some i then xs (a.s.entry i) else [a.s.entry i]
  J i := match mark (a.s.g.block i) with
    | none => [i]
    | some d => if d=i then [i] else xs i

def WordReserve (u : Input F P) (s : Frontline F P) (w : Books P) (xs : Nat→List Nat) :=
  ∀ i b,s.desk.s.candidate i=true → s.mark (s.desk.s.g.block i)=some b → i≠b →
    Ward u s.desk w i b (xs i)

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [Std.IsLinearOrder P]
    [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem signedNotes.reversed (mb : mark (a.s.g.block i)=some i) (xs : Nat→List Nat) :
    (signedNotes a mark xs).I i=xs (a.s.entry i) ∧
    (signedNotes a mark xs).J i=[i] := by simp [signedNotes,mb]

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem Station.entryDistinct (h : Station sc u s w)
    (si : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=some r) :
    s.desk.s.entry i≠i := fun e=>(h.armed.ready.live.book.parent _ _ si pr).2.2.1 
      (show s.desk.s.g.role (s.desk.s.entry i)=.plus by rw [e,si])

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem Station.gateOfOther (h : Station sc u s w)
    (si : s.desk.s.g.role i=.plus) (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (mb : s.mark (s.desk.s.g.block i)=some b) (ne : b≠i) : s.desk.s.entry i=b := by
  have m := h.armed.ready.active i r si pr
  rw [mb] at m
  exact m.2.resolve_right (fun e=>ne e.1)

namespace WordReserve

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] [DecidableEq F] [DecidableLE P] in
theorem empty (a : Ports s.desk s.mark w) (e : w.cs=[]) : WordReserve u s w xs := by
  intro i b _ m
  obtain ⟨j,mj,_⟩ := a.top _ _ m
  rw [e] at mj
  contradiction

variable (p : WordReserve u s w xs) (h : Station sc u s w)
include p h

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem backward (si : s.desk.s.g.role i=.plus)
    (pr : s.desk.s.prev (s.desk.s.g.block i)=some r)
    (mb : s.mark (s.desk.s.g.block i)=some i) :
    Ward u s.desk w (s.desk.s.entry i) i (xs (s.desk.s.entry i)) := by
  have a := h.armed.ready.live.book.entrance si pr
  exact p _ _ a.1 ((congrArg _ a.2).trans mb) (h.entryDistinct si pr)

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem outward (si : s.desk.s.g.role i=.plus)
    (mb : s.mark (s.desk.s.g.block i)=some b) (ne : b≠i) :
    Ward u s.desk w i b (xs i) :=
  p _ _ (h.armed.ready.live.book.candidate si) mb ne.symm

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem bundle (si : s.desk.s.g.role i=.plus)
    (pr : s.desk.s.prev (s.desk.s.g.block i)=some r) :
    Bundle u w ((signedNotes s.desk s.mark xs).I i++(signedNotes s.desk s.mark xs).J i) := by
  cases mb : s.mark (s.desk.s.g.block i) with
  | none => simpa [signedNotes,mb] using h.bareBundle si pr mb
  | some b =>
    by_cases ne : b=i
    · subst b
      have q := (p.backward h si pr mb).whole
      have a : (i::xs (s.desk.s.entry i)).Perm (xs (s.desk.s.entry i)++[i]) :=
        by change ([i]++xs (s.desk.s.entry i)).Perm _;exact List.perm_append_comm
      simp only [signedNotes,mb,↓reduceIte]
      exact ⟨fun e m=>by rw [←a.mem_iff,←a.mem_iff];exact q.real e m,q.saved.perm a⟩
    simpa [signedNotes,mb,ne,h.gateOfOther si pr mb ne] using (p.outward h si mb ne).whole

#print axioms backward
#print axioms bundle
end WordReserve
end PortChart.Exit
