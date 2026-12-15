import PortChartExitAtoms

/-! Extract an actual weighted odd-cut certificate from the current (possibly unordered) shelf and local invariants. Auxiliary axes may be unrelated to the cut list; no paired order, selected answer, or certificate is passed in. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


namespace Exit
open ParityDefect (defect)
open ParityPivotDual (col)
open ParityOptimal
variable {J : Type} {B N D E : List Nat} {M K : Nat → Nat → F}
    {S : J → Nat → Bool} {cs : List J} {q : J → Lex P} {p : Nat → Lex P}

structure Shelf (u : Input F P) (B N D E : List Nat) (M K : Nat → Nat → F) : Prop where
  part : (ends (graph u)).Perm (B++N)
  basis : Basis (normalized u) u.rows B
  rep : Represents (normalized u) u.rows B N D E M K
  distinct : ((B++D)++(N++E)).Nodup
  balance : D.length=E.length

structure Charges (sc : Scalars P) (u : Input F P) (B N D E : List Nat)
    (S : J → Nat → Bool) (q : J → Lex P) (cs : List J) (p : Nat → Lex P) : Prop where
  pairs : ∀ e∈graph u, col (B++D) p e.1 + col (B++D) p e.2=tagged sc u e
  same : ∀ j∈cs, 0<q j → ∀ e∈graph u, S j e.1=S j e.2
  odd : ∀ j∈cs, 0<q j → pop (S j) ((B++D)++(N++E))%2=1
  total : price p (D++E)=price q cs

omit [IntModule P] [LE P] [DecidableLE P] in
theorem Shelf.nodup (h : Shelf u B N D E M K) : (B++N).Nodup :=
  (List.nodup_append.mp ((grouping B N D E).nodup_iff.mp h.distinct)).1

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem bothEnds {a : Nat × Nat} (ha : a∈graph u) :
    a.1∈ends (graph u) ∧ a.2∈ends (graph u) := by
  obtain ⟨r,c⟩ := a
  obtain ⟨before,after,h⟩ := List.append_of_mem ha
  rw [h,ends_append,ends]
  exact ⟨List.mem_append_right _ List.mem_cons_self,
    List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem Charges.real (g : Charges sc u B N D E S q cs p) (h : Shelf u B N D E M K)
    {e : Nat × Nat} (he : e∈graph u) : col B p e.1+col B p e.2=tagged sc u e := by
  have f := bothEnds he
  have z := g.pairs _ he
  rw [signReal h.distinct (h.part.mem_iff.mp f.1),signReal h.distinct (h.part.mem_iff.mp f.2)] at z
  exact z

theorem Charges.inside (g : Charges sc u B N D E S q cs p) (h : Shelf u B N D E M K)
    (done : defect B (graph u)=0) {e : Nat × Nat} (he : e∈chosen u B) :
    p e.1+p e.2= -(tagged sc u e) := by
  obtain ⟨a,b⟩ := List.mem_filter.mp he
  have m : e∈graph u := List.mem_append_left _ a
  have fst : e.1∈B := of_decide_eq_true b
  have snd := (ParityDecode.partners done _ m).mp fst
  have eq := g.real h m
  rw [col,col,ite_eq_left fst,ite_eq_left snd] at eq
  grind

theorem Charges.outside (g : Charges sc u B N D E S q cs p) (h : Shelf u B N D E M K)
    (done : defect B (graph u)=0) {e : Nat × Nat} (he : e∈rest u B) :
    p e.1+p e.2=tagged sc u e := by
  obtain ⟨a,b⟩ := List.mem_filter.mp he
  have fst : e.1∉B := by simpa [ParityDecode.picked] using b
  have snd := mt (ParityDecode.partners done _ a).mpr fst
  have eq := g.real h a
  rw [col,col,ite_eq_right fst,ite_eq_right snd] at eq
  exact eq

variable [Std.IsLinearOrder P]

def witness (even : u.m%2=0) (h : Shelf u B N D E M K) (g : Charges sc u B N D E S q cs p)
    (nn : ∀ j∈cs,0≤q j) (df2 : ∀ i j, M i j≠0 → sep S q cs i j≤p i+p j)
    (done : defect B (graph u)=0) :
    TerminalOddCertificate.Proof (normalized u) u.rows (graph u) (tagged sc u) (chosen u B) J := by
  have sorted := canonical even h.part h.basis done
  have z := zipAxes h.balance
  have folded := zipOrder h.balance
  refine {
    N := rest u B, cuts := live q cs, aux := D.zip E, M := M, K := K,
    part := sorted.part, distinct := ?_, feasible := ParityTerminal.basis_perm _ _ h.basis sorted.rows,
    repr := ?_, a := p, q := q, s := S, realCut := ?_, oddCut := ?_, nonneg := ?_,
    df1in := fun _ he=>g.inside h done he, df1out := fun _ he=>g.outside h done he,
    df2 := ?_, paid := ?_ }
  · exact ((grouping B N D E).trans ((sorted.rows.append sorted.cols).append folded)).nodup_iff.mp h.distinct
  · rw [z.1,z.2]
    exact ParityDecode.arrange h.rep sorted.rows sorted.cols
  · intro j hj e he
    obtain ⟨m,pos⟩ := livePos nn hj
    exact g.same _ m pos _ (sorted.part.mem_iff.mpr he)
  · intro j hj
    obtain ⟨m,pos⟩ := livePos nn hj
    rw [←pop_perm _ folded]
    exact oddDummy h.part (g.same _ m pos) (g.odd _ m pos)
  · exact fun _ hj=>nn _ (List.mem_filter.mp hj).1
  · intro i j nz
    rw [liveSep nn]
    exact df2 i j nz
  · rw [←price_perm _ folded,livePrice nn,g.total]

#print axioms witness
end Exit
end PortChart
